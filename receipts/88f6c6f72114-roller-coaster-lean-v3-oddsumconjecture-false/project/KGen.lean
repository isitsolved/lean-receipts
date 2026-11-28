import KCheck.Search

/-!
This program makes the data for the files in `Cert/`. It runs the search as native code.
It prints the keys, the number of nodes of each table entry and the trees for the large entries.
`tools/gen_cert.py` reads this output and writes the Lean files.
-/

open RC

/-- The number of nodes that `search` opens. -/
partial def cnt (N fuel m : Nat) (st : St) (b : Nat) : Nat :=
  if closed N m st b then 1 else
  match fuel with
  | 0 => 1
  | fuel + 1 =>
    (kidList N m st).foldl
      (fun acc x => if x.1 ≤ b then acc + cnt N fuel (m + 1) x.2 (b - x.1) else acc) 1

/-- The number of nodes that `expand` opens. -/
def topCnt (N : Nat) : Nat → Nat → St → Nat → Nat
  | 0, _, _, _ => 1
  | d + 1, m, st, b =>
    if closed N m st b then 1 else
    (kidList N m st).foldl
      (fun acc x => if x.1 ≤ b then acc + topCnt N d (m + 1) x.2 (b - x.1) else acc) 1

def showSt (st : St) : String :=
  "[" ++ ", ".intercalate (st.map fun e => s!"({e.1}, {e.2})") ++ "]"

def showNode (x : Node) : String := s!"({x.1}, {showSt x.2.1}, {x.2.2})"

def showKey (k : List Nat) : String := "[" ++ ", ".intercalate (k.map toString) ++ "]"

partial def genTree (N limit : Nat) (idRef : IO.Ref Nat) (m : Nat) (st : St) (b : Nat)
    (key : Option (List Nat)) : IO Nat := do
  let id ← idRef.modifyGet (fun n => (n, n + 1))
  let mut d := 1
  for dd in [2, 3, 4, 5, 6, 7, 8] do
    if topCnt N dd m st b ≤ limit then d := dd
  match expand N d m st b with
  | none => throw (IO.userError "expand failed")
  | some L =>
    let mut lines : Array String := #[]
    let mut grp : Array Node := #[]
    let mut cost := 0
    for x in L do
      let c := cnt N (N - x.1) x.1 x.2.1 x.2.2
      if c > limit then
        if grp.size > 0 then
          lines := lines.push s!"GROUP {cost} {grp.size}"
          for y in grp do lines := lines.push (showNode y)
          grp := #[]; cost := 0
        let cid ← genTree N limit idRef x.1 x.2.1 x.2.2 none
        lines := lines.push s!"BIG {cid}"
        lines := lines.push (showNode x)
      else
        if cost + c > limit && grp.size > 0 then
          lines := lines.push s!"GROUP {cost} {grp.size}"
          for y in grp do lines := lines.push (showNode y)
          grp := #[]; cost := 0
        grp := grp.push x
        cost := cost + c
    if grp.size > 0 then
      lines := lines.push s!"GROUP {cost} {grp.size}"
      for y in grp do lines := lines.push (showNode y)
    IO.println s!"TREE {id} {N} {d} {m} {b} {topCnt N d m st b}"
    match key with
    | some k => IO.println s!"KEY {showKey k}"
    | none => IO.println s!"ST {showSt st}"
    for l in lines do IO.println l
    IO.println "ENDTREE"
    return id

def main (args : List String) : IO UInt32 := do
  let limit := (args.headD "600").toNat!
  let idRef ← IO.mkRef 0
  for r in [1, 2, 3, 4, 5, 6, 7] do
    let ords := allOrds r
    IO.println s!"ORDS {r} {ords.length}"
    for k in ords do IO.println (showKey k)
    for q in List.range 16 do
      if tab r q != 0 then
        let mut i := 0
        for k in ords do
          match lookupRaw k q with
          | none => IO.println s!"ENTRY {r} {q} {i} 0"
          | some v =>
            let N := r + q
            let st := mkSt k
            if !(search N q r st v) then throw (IO.userError s!"search false {r} {q} {i}")
            let c := cnt N q r st v
            if c > limit then
              let id ← genTree N limit idRef r st v (some k)
              IO.println s!"BIGENTRY {r} {q} {i} {v} {id}"
            else
              IO.println s!"ENTRY {r} {q} {i} {c}"
          i := i + 1
  IO.println s!"MAIN {lookup [] 17}"
  return 0
