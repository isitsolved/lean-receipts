import Hobbs.R2.TAdvance
import Hobbs.R2.GRename

/-! A certified change of branch labels and row order. Each unoriented
incidence, both permutations, and the short/long tags are checked. -/
namespace Hobbs.MiddleGraph
variable {D F : Pattern} {T U : Table} {m n i j : Nat}

def atN (p : List Nat) (i : Nat) := p[i]?.getD 0

structure Change where
  verts : List Nat
  rows : List Nat
deriving Repr

namespace Change
variable (s : Change)

def dv := atN s.verts
def de := atN s.rows

def castTable (D : Pattern) (T : Table) : Table :=
  List.ofFn (fun i : Fin D.rows.length =>
    (fromAt D.rows i,toAt D.rows i,weightAt T (s.de i)))

@[simp] theorem length : (s.castTable D T).length = D.rows.length := by simp [castTable]

theorem index {i : Nat} (hi : i < D.rows.length) :
    (s.castTable D T)[i]? = some (fromAt D.rows i,toAt D.rows i,weightAt T (s.de i)) := by
  have h : i < (s.castTable D T).length := by simpa using hi
  rw [List.getElem?_eq_getElem h]
  simp [castTable]

def respects (n : Nat) (D F : Pattern) : Bool :=
  ((List.range n).map s.dv).isPerm (List.range n) &&
  ((List.range D.rows.length).map s.de).isPerm (List.range F.rows.length) &&
  erase D.rows == D.rows &&
  (List.range D.rows.length).all (fun i =>
    fromAt D.rows i < n && toAt D.rows i < n &&
      (Search.step F.rows (s.de i) (s.dv (fromAt D.rows i)) ==
        some (s.dv (toAt D.rows i)))) &&
  D.family.all (fun c => c.all (· < D.rows.length) && F.family.any (fun q =>
    (c.map s.de).isPerm q && (D.small.contains c == F.small.contains q)))

theorem preserving (ok : s.respects n D F = true) (real : Fits F T) :
    ∃ U, Fits D U ∧ ∃ r : Relabel U T n, r.edge = s.de := by
  simp only [respects,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.isPerm_iff,
    beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨vp,ep⟩,blank⟩,ends⟩,tags⟩ := ok
  have len : F.rows.length = T.length := by rw [← real.shape,erase_length]
  have num : Numbered (s.castTable D T) n := by
    intro i h
    rw [length] at h
    have z := ends i (List.mem_range.mpr h)
    rw [fromAt,toAt,index _ h]
    exact z.1
  let r : Relabel (s.castTable D T) T n := {
    vert := s.dv
    edge := s.de
    vperm := vp
    eperm := by rw [length,← len]; exact ep
    numbered := num
    same := by
      intro i h
      rw [length] at h
      simp only [fromAt,toAt,weightAt,index _ h]
      refine ⟨?_,rfl⟩
      change usable T (s.de i) (s.dv (fromAt D.rows i)) (s.dv (toAt D.rows i))
      rw [← erase_usable,real.shape]
      refine ⟨Renaming.mem ep h,?_⟩
      have z := (ends i (List.mem_range.mpr h)).2
      unfold Search.step at z
      split at z
      · exact .inl ⟨by assumption,Option.some.inj z⟩
      · split at z
        · exact .inr ⟨Option.some.inj z,by assumption⟩
        · contradiction }
  refine ⟨_,⟨?_,r.inverse.valid real.valid,?_,?_⟩,r,rfl⟩
  · have same : erase (s.castTable D T) = erase D.rows := by
      apply List.ext_getElem?
      intro i
      simp only [erase,List.getElem?_map]
      by_cases h : i < D.rows.length
      · rw [index _ h]
        simp [fromAt,toAt,List.getElem?_eq_getElem h]
      · rw [List.getElem?_eq_none (by rw [length]; omega),List.getElem?_eq_none (by omega)]
    exact same.trans blank
  · intro i h
    rw [← (r.same _ h).2]
    exact real.positive _ (r.edge_lt h)
  · intro c hc
    obtain ⟨b,q,hq,perm,mark⟩ := tags _ hc
    have h : ∀ i ∈ c, i < (s.castTable D T).length := by
      intro i m
      rw [length]
      exact b i m
    have eq : massAt T q = massAt (s.castTable D T) c := by
      rw [← mass_perm T perm,massAt,massAt,List.map_map]
      congr 1
      exact List.map_congr_left (fun i hi => (r.same _ (h _ hi)).2)
    have tag : c ∈ D.small ↔ q ∈ F.small := by
      rw [← List.contains_iff_mem,← List.contains_iff_mem,mark]
    rw [tag,real.classify q hq,eq]
end Change
end Hobbs.MiddleGraph
