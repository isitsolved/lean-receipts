import Axis
import Strip
set_option autoImplicit false
namespace Grid

theorem strip_min {k : Nat} {L : Points} (bd : Sub (cells L) (Strip (2*k)))
    (win : Spans (cells L) (Strip (2*k))) : k+2 ≤ L.length := by
  by_cases u : k+2 ≤ L.length
  · exact u
  have p := (project (m:=k) (n:=1) bd win).2 (by omega)
  have dx := p.nodup_iff.mpr (line_nd _ _)
  obtain ⟨i,j,h,a,b⟩ := ((strip_iff bd).mp win).2
  obtain ⟨x,_,e⟩ := (even_mem p).mp ((xproj L i).mpr ⟨0,a⟩)
  obtain ⟨y,_,f⟩ := (even_mem p).mp ((xproj L j).mpr ⟨1,b⟩)
  unfold Near at h
  have v : i=j := by omega
  have g : (i,0) = (j,1) := unique dx a b v
  simp at g

def diagPts (k : Nat) : Points := (List.range (k+1)).map fun i => (2*i,2*i)

theorem diagonal_tree (k : Nat) (S : Cells) (p : ∀ i, i ≤ k → S (2*i) (2*i)) :
    Tree S (frame k) := by
  induction k with
  | zero => exact .dot (p 0 (by omega))
  | succ k ih =>
    let B := Box.mk (2*(k+1)) (2*(k+1)) (2*(k+1)) (2*(k+1))
    have f : Tree S B := .dot (p (k+1) (by omega))
    have h : (frame k).Join B := by simp only [Box.Join, frame,B]; omega
    have e : (frame k).hull B = frame (k+1) := by
      simp only [frame, Box.hull,B,Box.mk.injEq]
      omega
    rw [← e]
    exact .node (ih (fun i a => p i (by omega))) f h

theorem square_attain (k : Nat) :
    ∃ L : Points, L.length = k+1 ∧ Sub (cells L) (frame k).mem ∧ Spans (cells L) (frame k).mem := by
  refine ⟨diagPts k,by simp [diagPts],?_,?_⟩
  · intro x y g
    obtain ⟨i,h,e⟩ := List.mem_map.mp g
    have w := List.mem_range.mp h
    simp only [Prod.mk.injEq] at e
    simp only [frame, Box.mem, Inside]
    omega
  · apply Tree.fills
    exact diagonal_tree k _ (fun i h => List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)

def stripPts (k : Nat) : Points := (0,1) :: (List.range (k+1)).map fun i => (2*i,0)

theorem strip_attain (k : Nat) :
    ∃ L : Points, L.length = k+2 ∧ Sub (cells L) (Strip (2*k)) ∧ Spans (cells L) (Strip (2*k)) := by
  have b : Sub (cells (stripPts k)) (Strip (2*k)) := by
    intro x y g
    simp only [cells, stripPts, List.mem_cons, Prod.mk.injEq, List.mem_map, List.mem_range] at g
    unfold Strip
    rcases g with h|⟨i,h,e⟩ <;> omega
  have p (i) (d : i ≤ k) : cells (stripPts k) (2*i) 0 :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)
  have f (i) (d : i ≤ k) : Hit (cells (stripPts k)) (2*i) := ⟨0,by decide,p i d⟩
  refine ⟨stripPts k,by simp [stripPts],b,ladder b ⟨f 0 (by omega),f k (by omega),?_⟩
      ⟨0,0,by unfold Near; omega,p 0 (by omega), List.mem_cons_self⟩⟩
  intro x hx
  by_cases v : x=2*(x/2)
  · left
    exact v.symm ▸ f (x/2) (by omega)
  · right
    rw [show x+1=2*(x/2+1) by omega]
    exact f _ (by omega)

#print axioms strip_min
#print axioms square_attain
#print axioms strip_attain
end Grid

