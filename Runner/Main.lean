import Runner.Falsify.Registry
import Runner.Handler
import Runner.Postgres

/-!
# `sqlemma-run`

The Lean side of the conformance harness (`SPEC.md` §9.2): reads one
JSON request per line on standard input and writes one JSON response per line on
standard output, flushing after each, until end of input. All the work is in the
pure `handleLine`, which `falsify` requests answer with the registry's probes
(`Runner/Falsify/Registry.lean`); this loop only does IO. Nothing else is written
to standard output; a bad command line is reported on standard error.

Usage: `sqlemma-run [--max-rows N]`, where `N` is the limit of the resource guard
(`SPEC.md` §9.3, default `Runner.defaultMaxRows`).
-/

open Sqlemma Runner

/-- The row limit from the command line. -/
def parseArgs : List String → Except String Nat
  | [] => pure defaultMaxRows
  | ["--max-rows", n] => match n.toNat? with
    | some k => pure k
    | none => throw s!"--max-rows needs a natural number, got {n}"
  | _ => throw "usage: sqlemma-run [--max-rows N]"

/-- The request loop. Core's `repeat` is the loop, since the number of lines is not
known in advance; every step of it is the total function `handleLine`. Exits 0 at
end of input and 2 on a bad command line. -/
def main (args : List String) : IO UInt32 := do
  let maxRows ← match parseArgs args with
    | .ok n => pure n
    | .error msg => IO.eprintln msg; return 2
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut st : State Sqlemma.Postgres := []
  -- `getLine` returns the empty string only at end of input; a blank line is "\n".
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let (st', out) := handleLine postgres probes maxRows st line
    st := st'
    stdout.putStrLn out
    stdout.flush
  return 0
