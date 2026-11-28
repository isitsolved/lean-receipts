import RCCheck.Check

/-- Runs the same check as the Lean proof, as a standalone program.
With an argument `n`, only entries of total length at most `n` are checked. -/
def main (args : List String) : IO UInt32 := do
  IO.println s!"entries: {RC.entriesL.length}"
  match args with
  | [a] =>
    let n := a.toNat!
    let es := RC.entriesL.filter (fun e => e.key.length + e.q ≤ n)
    let ok := es.all (fun e => RC.search RC.lookup (e.key.length + e.q) 6 e.q e.key e.v)
    IO.println s!"checked {es.length} entries of length <= {n}: {ok}"
    return (if ok then 0 else 1)
  | _ =>
    let ok := RC.checkAll ()
    IO.println s!"checkAll: {ok}"
    return (if ok then 0 else 1)
