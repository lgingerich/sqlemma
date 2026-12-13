import Api.Handler

/-!
# `sqlemma-api`

The public JSON-lines optimization and verification API executable (`SPEC.md`
§11, §12 M7.2): reads one JSON request per line on standard input and writes
one JSON response per line on standard output, flushing after each, until end
of input. All request logic lives in the pure total `Sqlemma.Api.handleLine`;
this module only performs stdio framing.
-/

open Sqlemma.Api

/-- The JSON-lines request loop. Exits 0 at end of input. -/
def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (handleLine line)
    stdout.flush
  return 0
