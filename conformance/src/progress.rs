//! The progress lines of `check` and `falsify`, and their estimate of the time left.
//!
//! **What work is measured in.** Query records: before a run, every selected file is parsed and
//! its query records that apply to PostgreSQL counted (its *weight*), which costs a few seconds
//! for the whole corpus and needs no runner. A file in progress counts the share of its query
//! jobs done.
//!
//! **The estimate.** The cost of a query record differs by orders of magnitude between files: a
//! query over a 10-row table falsifies in a millisecond, one over a 1,000-row `index/*` table
//! can take seconds. So the rate is measured per directory (`test/index/between/1000`,
//! `test/random/expr`, …), whose files share their tables' sizes and query shapes: worker
//! seconds per query record over the files of the directory that are done or in progress, this
//! run and earlier ones. The time left is the remaining weight of each directory at its rate,
//! divided among the workers. A directory none of whose files has started yet has no rate; its
//! weight is listed apart and left out of the estimate, which is then a lower bound, and the
//! line says so. The spread of the measured rates is printed with it, so the reader can judge
//! how far one directory's rate stands for another's.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::time::Duration;

use crate::schedule::{FileProgress, Phase};

/// A duration as `1h05m`, `3m07s` or `12s`.
pub fn show_duration(d: Duration) -> String {
    let s = d.as_secs();
    if s >= 3600 {
        format!("{}h{:02}m", s / 3600, (s % 3600) / 60)
    } else if s >= 60 {
        format!("{}m{:02}s", s / 60, s % 60)
    } else {
        format!("{s}s")
    }
}

/// A count with thousands separators.
fn show_count(n: u64) -> String {
    let digits = n.to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

/// A count as a float, for estimates. Counts here are far below 2^52, where the conversion is
/// exact.
#[expect(clippy::cast_precision_loss, reason = "counts here are far below 2^52")]
fn approx(n: usize) -> f64 {
    n as f64
}

/// A count as a float, for estimates (see [`approx`]).
#[expect(clippy::cast_precision_loss, reason = "counts here are far below 2^52")]
fn approx64(n: u64) -> f64 {
    n as f64
}

/// A non-negative estimate rounded to a count; a negative or non-finite one is 0.
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "the value is checked to be finite and non-negative, and saturates above u64::MAX"
)]
fn rounded(x: f64) -> u64 {
    if x.is_finite() && x > 0.0 {
        x.round() as u64
    } else {
        0
    }
}

/// A rate of seconds per query record, in the unit that reads best.
fn show_rate(seconds: f64) -> String {
    if seconds >= 1.0 {
        format!("{seconds:.1} s")
    } else {
        format!("{:.2} ms", seconds * 1000.0)
    }
}

/// The directory of a test file: the group whose rate estimates its cost.
pub fn group_of(file: &str) -> &str {
    file.rsplit_once('/').map_or("", |(dir, _)| dir)
}

/// One file of the selection, as the estimate sees it.
#[derive(Clone, Debug, PartialEq)]
pub struct Planned {
    pub name: String,
    /// Its query records that apply to PostgreSQL.
    pub weight: u64,
}

/// A file finished before this run (a complete line of the results file).
#[derive(Clone, Debug, PartialEq)]
pub struct Earlier {
    pub name: String,
    pub weight: u64,
    pub seconds: f64,
}

/// What the progress lines are computed from, besides the run's own [`FileProgress`].
pub struct Estimator {
    /// The files this run runs, in its order (the order of [`FileProgress`]).
    pub run: Vec<Planned>,
    /// The selected files finished before this run.
    pub earlier: Vec<Earlier>,
    /// Workers.
    pub jobs: usize,
}

/// Measured weight and worker seconds of a directory.
#[derive(Default, Clone, Copy)]
struct Measured {
    weight: f64,
    seconds: f64,
}

/// What the progress report is computed from: every file's state summed up.
struct Snapshot<'a> {
    measured: BTreeMap<&'a str, Measured>,
    done_files: usize,
    done_weight: f64,
    /// The remaining weight of every file not done, with its directory.
    remaining: Vec<(&'a str, f64)>,
    /// Files in flight: name, time since taken up, jobs counted and jobs.
    in_flight: Vec<(&'a str, Duration, usize, Option<usize>)>,
    /// Worker seconds of the files of this run.
    worker_seconds: f64,
}

impl Estimator {
    /// Sums up the earlier files and every file of this run.
    fn snapshot<'a>(&'a self, files: &[FileProgress]) -> Snapshot<'a> {
        let mut s = Snapshot {
            measured: BTreeMap::new(),
            done_files: self.earlier.len(),
            done_weight: 0.0,
            remaining: Vec::new(),
            in_flight: Vec::new(),
            worker_seconds: 0.0,
        };
        for e in &self.earlier {
            let m = s.measured.entry(group_of(&e.name)).or_default();
            m.weight += approx64(e.weight);
            m.seconds += e.seconds;
            s.done_weight += approx64(e.weight);
        }
        for (plan, p) in self.run.iter().zip(files) {
            let weight = approx64(plan.weight);
            // The share of the file that is done.
            let share = match (p.phase, p.jobs) {
                (Phase::Done, _) => 1.0,
                (_, Some(jobs)) if jobs > 0 => approx(p.counted) / approx(jobs),
                (_, Some(_)) => 1.0,
                (_, None) => 0.0,
            };
            s.worker_seconds += p.seconds;
            if p.phase == Phase::Done {
                s.done_files += 1;
            }
            s.done_weight += share * weight;
            if share > 0.0 || p.seconds > 0.0 {
                let m = s.measured.entry(group_of(&plan.name)).or_default();
                m.weight += share * weight;
                m.seconds += p.seconds;
            }
            if share < 1.0 {
                s.remaining
                    .push((group_of(&plan.name), (1.0 - share) * weight));
            }
            if let Some(running) = p.running_for {
                s.in_flight
                    .push((plan.name.as_str(), running, p.counted, p.jobs));
            }
        }
        s
    }

    /// The progress report: totals, the estimate and the files in flight, one item per line.
    pub fn render(&self, elapsed: Duration, files: &[FileProgress]) -> String {
        let total_files = self.earlier.len() + self.run.len();
        let total_weight: u64 = self
            .earlier
            .iter()
            .map(|e| e.weight)
            .chain(self.run.iter().map(|p| p.weight))
            .sum();
        let Snapshot {
            measured,
            done_files,
            done_weight,
            remaining,
            mut in_flight,
            worker_seconds,
        } = self.snapshot(files);
        let rate = |g: &str| {
            measured
                .get(g)
                .filter(|m| m.weight > 0.0)
                .map(|m| m.seconds / m.weight)
        };
        let mut estimated = 0.0;
        let mut unknown: BTreeMap<&str, f64> = BTreeMap::new();
        for (group, weight) in &remaining {
            match rate(group) {
                Some(r) => estimated += r * weight,
                None => *unknown.entry(group).or_default() += weight,
            }
        }
        let mut out = String::new();
        let percent = if total_weight > 0 {
            100.0 * done_weight / approx64(total_weight)
        } else {
            100.0
        };
        let _ = writeln!(
            out,
            "[progress {}] files {done_files}/{total_files}, query records ~{}/{} ({percent:.1}%), \
             worker time this run {}",
            show_duration(elapsed),
            show_count(rounded(done_weight)),
            show_count(total_weight),
            show_duration(Duration::from_secs_f64(worker_seconds)),
        );
        let wall = estimated / approx(self.jobs.max(1));
        let rates: Vec<(&str, f64)> = measured
            .iter()
            .filter(|(_, m)| m.weight > 0.0)
            .map(|(g, m)| (*g, m.seconds / m.weight))
            .collect();
        let slowest = rates.iter().copied().max_by(|a, b| a.1.total_cmp(&b.1));
        let fastest = rates.iter().copied().min_by(|a, b| a.1.total_cmp(&b.1));
        let _ = write!(
            out,
            "  estimate: {} left at {} workers{}, from the cost per query record of {} \
             directories",
            show_duration(Duration::from_secs_f64(wall)),
            self.jobs.max(1),
            if unknown.is_empty() { "" } else { " AT LEAST" },
            rates.len()
        );
        if let (Some((fast_dir, fast)), Some((slow_dir, slow))) = (fastest, slowest)
            && slow > fast * 10.0
        {
            let _ = write!(
                out,
                "; it ranges from {} ({fast_dir}) to {} ({slow_dir}) per record, so this is rough",
                show_rate(fast),
                show_rate(slow)
            );
        }
        out.push('\n');
        write_unknown(&mut out, &unknown);
        write_in_flight(&mut out, &mut in_flight);
        out
    }
}

/// The directories left out of the estimate, largest first.
fn write_unknown(out: &mut String, unknown: &BTreeMap<&str, f64>) {
    if unknown.is_empty() {
        return;
    }
    let weight: f64 = unknown.values().sum();
    let mut largest: Vec<(&str, f64)> = unknown.iter().map(|(g, w)| (*g, *w)).collect();
    largest.sort_by(|a, b| b.1.total_cmp(&a.1).then(a.0.cmp(b.0)));
    let shown: Vec<String> = largest
        .iter()
        .take(4)
        .map(|(g, w)| format!("{g} ~{}", show_count(rounded(*w))))
        .collect();
    let _ = writeln!(
        out,
        "  not in the estimate: ~{} query records in {} directories none of whose files has run \
         yet ({}{})",
        show_count(rounded(weight)),
        unknown.len(),
        shown.join(", "),
        if largest.len() > 4 { ", …" } else { "" }
    );
}

/// The files in flight, longest running first.
fn write_in_flight(out: &mut String, in_flight: &mut [(&str, Duration, usize, Option<usize>)]) {
    if in_flight.is_empty() {
        return;
    }
    in_flight.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    let shown: Vec<String> = in_flight
        .iter()
        .map(|(name, running, counted, jobs)| match jobs {
            Some(jobs) => format!(
                "{name} {} ({counted}/{jobs} queries)",
                show_duration(*running)
            ),
            None => format!("{name} {} (statements)", show_duration(*running)),
        })
        .collect();
    let _ = writeln!(out, "  in flight: {}", shown.join(", "));
}

#[cfg(test)]
mod tests {
    use super::*;

    fn file(phase: Phase, counted: usize, jobs: Option<usize>, seconds: f64) -> FileProgress {
        FileProgress {
            phase,
            counted,
            jobs,
            seconds,
            running_for: match phase {
                Phase::Reading | Phase::Querying => Some(Duration::from_secs(90)),
                Phase::Waiting | Phase::Done => None,
            },
        }
    }

    fn planned(name: &str, weight: u64) -> Planned {
        Planned {
            name: name.into(),
            weight,
        }
    }

    #[test]
    fn durations_and_counts_read_well() {
        assert_eq!(show_duration(Duration::from_secs(12)), "12s");
        assert_eq!(show_duration(Duration::from_secs(187)), "3m07s");
        assert_eq!(show_duration(Duration::from_mins(65)), "1h05m");
        assert_eq!(show_count(1_234_567), "1,234,567");
        assert_eq!(show_count(12), "12");
        assert_eq!(
            group_of("test/index/between/10/slt_good_0.test"),
            "test/index/between/10"
        );
    }

    /// Each directory's remaining work is estimated at its own rate; a directory with no rate is
    /// left out and named, and the estimate says it is a lower bound; a wide spread of rates is
    /// called rough.
    #[test]
    fn the_estimate_is_per_directory_and_says_what_it_leaves_out() {
        let estimator = Estimator {
            run: vec![
                planned("test/a/x.test", 100),
                planned("test/a/y.test", 100),
                planned("test/b/x.test", 10),
                planned("test/c/x.test", 1000),
            ],
            earlier: vec![Earlier {
                name: "test/b/w.test".into(),
                weight: 10,
                seconds: 100.0,
            }],
            jobs: 2,
        };
        let files = [
            file(Phase::Done, 4, None, 10.0),
            file(Phase::Querying, 1, Some(4), 2.5),
            file(Phase::Waiting, 0, None, 0.0),
            file(Phase::Waiting, 0, None, 0.0),
        ];
        let text = estimator.render(Duration::from_secs(60), &files);
        // Done: b/w (10), a/x (100), a quarter of a/y (25) of 1220.
        assert!(
            text.contains("files 2/5, query records ~135/1,220 (11.1%), worker time this run 12s"),
            "{text}"
        );
        // a at 0.1 s per record: 75 left; b at 10 s: 10 left; 107.5 s over 2 workers.
        assert!(
            text.contains("estimate: 53s left at 2 workers AT LEAST"),
            "{text}"
        );
        assert!(
            text.contains("from 100.00 ms (test/a) to 10.0 s (test/b)"),
            "{text}"
        );
        assert!(
            text.contains("~1,000 query records in 1 directories"),
            "{text}"
        );
        assert!(text.contains("test/c ~1,000"), "{text}");
        assert!(
            text.contains("in flight: test/a/y.test 1m30s (1/4 queries)"),
            "{text}"
        );
    }
}
