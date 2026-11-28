import Lean

namespace Bond8

abbrev Graph := List (Nat × Nat)
abbrev Block := List Nat
abbrev Part := List (Block × Nat)

-- Each partition of 0,...,n-1 occurs once, by inserting its greatest vertex.
def inBlocks (v : Nat) : List Block → List (List Block)
  | [] => []
  | b :: bs => ((v :: b) :: bs) :: (inBlocks v bs).map (b :: ·)

def partitions : Nat → List (List Block)
  | 0 => [[]]
  | n+1 => (partitions n).bind fun p => ([n] :: p) :: inBlocks n p

def connected (edges : Graph) (s : Block) : Bool := Id.run do
  let mut reached := s.take 1
  for _ in s do
    reached := s.filter fun v => reached.contains v || reached.any fun w =>
      edges.contains (v,w) || edges.contains (w,v)
  return reached.length == s.length

def weights : List Block → List Part
  | [] => [[]]
  | b :: bs => (List.range b.length).bind fun w => (weights bs).map ((b,w) :: ·)

-- In a coarser block merging r finer blocks, the additional weight is 0..r-1.
def below (p u : Part) : Bool :=
  p.all (fun b => u.any (fun a => b.1.all a.1.contains)) &&
  u.all fun a =>
    let pieces := p.filter fun b => b.1.all a.1.contains
    let w := (pieces.map Prod.snd).foldl (·+·) 0
    decide (w ≤ a.2 ∧ a.2 < w + pieces.length)

def coeffs (n : Nat) (edges : Graph) : List Int := Id.run do
  let ps := (partitions n).filter fun p => p.all (connected edges)
  let mut previous : List (Part × Int) := []
  for rank in List.range n do
    let level := (ps.filter (fun p => p.length == n-rank)).bind weights
    let vals := level.map fun u =>
      let s := (previous.filter (fun z => below z.1 u)).foldl (fun a z => a+z.2) 0
      (u, if rank == 0 then 1 else -s)
    previous := vals ++ previous
  return (List.range n).map fun w =>
    (previous.filter (fun z => z.1.length == 1 && (z.1.map Prod.snd) == [w])).foldl
      (fun a z => a+z.2) 0

def path : Graph := [(0,1),(1,2)]
def triangle : Graph := (0,2)::path
def cycle : Graph := [(0,1),(1,2),(2,3),(3,4),(4,0)]
def chorded : Graph := (0,3)::cycle

def product (a b : List Int) : List Int :=
  (List.range (a.length + b.length - 1)).map fun d =>
    (List.range (d+1)).foldl (fun v i => v + a.getD i 0 * b.getD (d-i) 0) 0

def difference := List.zipWith (·-·) (product (coeffs 3 triangle) (coeffs 5 chorded))
  (product (coeffs 3 path) (coeffs 5 cycle))

-- Scaled values 64*f(-3/2), 64*f'(-3/2), 64*f''(-3/2) at degree <= 6.
def jet (p : List Int) (j : Nat) : Int :=
  (List.range p.length).foldl (fun s i =>
    if i < j then s else
    let k := i-j
    let fall : Nat := (List.range j).foldl (fun a h => a*(i-h)) 1
    s + p.getD i 0 * (fall : Int) * (-3)^k * 2^(6-k)) 0

def passesLaguerre (p : List Int) : Prop := 0 ≤ (jet p 1)^2 - jet p 0 * jet p 2

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem coefficients_correct : difference = [8,82,271,396,271,82,8] := by decide

theorem witness_fails_necessary_condition : ¬ passesLaguerre difference := by
  rw [coefficients_correct]
  unfold passesLaguerre
  decide

end Bond8

