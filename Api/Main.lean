import Api.Handler
import Api.PostgresCodec
import Api.DataFusionCodec

/-!
# `sqlemma-api`

The public JSON-lines optimization and verification API executable (`SPEC.md`
§11, §12 M7.2, M8.2): selects a SQL dialect (`postgres` by default, or
`--dialect postgres|datafusion`), reads one JSON request per line on standard
input, and writes one JSON response per line on standard output, flushing after
each, until end of input. All request logic lives in the pure total
`Sqlemma.Api.handleLine`; this module only performs CLI dispatch and stdio
framing.
-/

open Sqlemma.Api

/-- Run the JSON-lines request loop with a pure per-line handler. Exits 0 at EOF. -/
private def runLoop (step : String → String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (step line)
    stdout.flush
  return 0

/-- CLI entry point: accepts `[]`, `["--dialect", "postgres"]`, or `["--dialect", "datafusion"]`. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--dialect", "postgres"] => runLoop (handleLine postgresCodec)
  | ["--dialect", "datafusion"] => runLoop (handleLine dataFusionCodec)
  | _ =>
    let stderr ← IO.getStderr
    stderr.putStrLn "usage: sqlemma-api [--dialect postgres|datafusion]"
    return 1
