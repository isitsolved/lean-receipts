import Hobbs.R2.TSearch

/-! Checking template data and passing the actual ear to a numerical
plan. The indices of an old cycle are expanded in their original order. -/
namespace Hobbs.MiddleGraph
open Search
variable {T U : Table} {i j k l d e : Nat} {I : Band}

structure Pattern where
  rows : Table
  family : Family
  small : Family
deriving Repr

def Positive (T : Table) := ∀ i < T.length, 0 < weightAt T i

structure Fits (D : Pattern) (T : Table) : Prop where
  shape : erase T = D.rows
  valid : ValidCycles T
  positive : Positive T
  classify : ∀ c ∈ D.family, c ∈ D.small ↔ massAt T c ≤ 20

def verified (T : Table) (L : Family) (p : List (Band × Band)) :=
  L.length == p.length && (L.zip p).all (fun (c,h) => cert T c h)

theorem verified_cycles {L : Family} {p} (h : verified T L p = true) :
    ∀ c ∈ L, Cycle T c := by
  induction L generalizing p with
  | nil => simp
  | cons c L ih =>
    cases p with
    | nil => simp [verified] at h
    | cons a p =>
      simp only [verified,List.length_cons,beq_iff_eq,Nat.succ.injEq,List.zip_cons_cons,
        List.all_cons,Bool.and_eq_true] at h
      intro t ht
      rcases List.mem_cons.mp ht with e|m
      · subst t
        exact cert_cycle h.2.1
      · exact ih (p := p) (by simp [verified,h.1,h.2.2]) t m

theorem mass_perm {I J : Band} (T : Table) (h : I.Perm J) :
    massAt T I = massAt T J := (h.map _).sum_nat

theorem mass_original {r : Row} (h : Positive T) (z : 0 < r.2.2) : Positive (T ++ [r]) := by
  intro t ht
  by_cases m : t < T.length
  · rw [weightAt,List.getElem?_append_left m]
    exact h _ m
  · simp at ht
    rw [weightAt,List.getElem?_append_right (by omega), show t-T.length=0 by omega]
    exact z

theorem positive_cut (k : Nat) (h : Positive T) (hi : i < T.length)
    (hl : 0 < l) (hl' : l < weightAt T i) : Positive (cutAt T k i l) := by
  intro t ht
  rw [cut_length _ _ _ _ hi] at ht
  rcases (show t < i ∨ t = i ∨ t = i+1 ∨ i+1 < t by omega) with p|p|p|p
  · have cost := cut_weight hi (Nat.le_of_lt hl') k t (by omega)
    rw [turn,if_pos p] at cost
    have := h t (by omega)
    simpa [massAt] using (cost.symm ▸ this : 0 < massAt (cutAt T k i l) [t])
  · subst t
    have tr : (T.take i).length = i := by simp; omega
    rw [weightAt,cutAt,List.getElem?_append_left (by simp [cutRow,tr]),
      List.getElem?_append_right (by omega), tr,Nat.sub_self]
    exact hl
  · subst t
    have tr : (T.take i).length = i := by simp; omega
    rw [weightAt,cutAt,List.getElem?_append_left (by simp [cutRow,tr]),
      List.getElem?_append_right (by omega), tr,Nat.add_sub_cancel_left]
    exact Nat.sub_pos_of_lt hl'
  · have cost := cut_weight hi (Nat.le_of_lt hl') k (t-1) (by omega)
    rw [turn,if_neg (by omega),if_neg (by omega),show t-1+1=t by omega] at cost
    have := h (t-1) (by omega)
    simpa [massAt] using (cost.symm ▸ this : 0 < massAt (cutAt T k i l) [t])

theorem positive_expand (h : Positive T) (g : GoodExpand T k i j l d e) :
    Positive (expand T k i j l d e) := by
  obtain ⟨⟨ij,b,l0,ls,d0,ds,dl⟩,ep,_⟩ := g
  have a : i < T.length := by omega
  apply mass_original (r := (k,k+1,e)) _ ep
  apply positive_cut _ (positive_cut k h a l0 ls) (by rw [cut_length _ _ _ _ a]; omega)
  · split <;> omega
  · split
    · subst j
      have tr : (T.take i).length = i := by simp; omega
      rw [weightAt,cutAt,List.getElem?_append_left (by simp [cutRow,tr]),
        List.getElem?_append_right (by omega), tr,Nat.add_sub_cancel_left]
      change d-l < weightAt T i - l
      omega
    · have cost := cut_weight a (Nat.le_of_lt ls) k j b
      rw [turn,if_neg (by omega),if_neg (by omega)] at cost
      simp only [massAt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at cost
      omega

def daughter (D : Pattern) (k i j : Nat) (z : Plan) (F : Family) : Pattern :=
  ⟨expand D.rows k i j 0 0 0,z.old ++ z.fresh,F⟩

structure Checks (D : Pattern) (k i j : Nat) (z : Plan) : Prop where
  order : z.n = D.rows.length + 3
  before : ∀ c ∈ D.family, Cycle D.rows c
  old : ∀ c ∈ z.old, ∃ q ∈ D.family, c = spread i j q ∧ (c ∈ z.low ↔ q ∈ D.small)
  allCycles : ∀ c ∈ z.old ++ z.fresh, Cycle (expand D.rows k i j 0 0 0) c
  full : covers (expand D.rows k i j 0 0 0) z.fresh = true
  outcome : ∀ F ∈ z.targets, ∀ c ∈ z.old, c ∈ F ↔ c ∈ z.low

theorem advance {D : Pattern} {z : Plan} (shape : Fits D T)
    (ok : Checks D k i j z) (solved : ¬ z.test.Feasible)
    (g : GoodExpand T k i j l d e) (valid : ValidCycles (expand T k i j l d e))
    (new : NewShort (expand T k i j l d e)) :
    ∃ F ∈ z.targets, Fits (daughter D k i j z F) (expand T k i j l d e) := by
  let R := expand T k i j l d e
  have er : erase R = expand D.rows k i j 0 0 0 := by rw [← shape.shape,← erase_expand]
  have all (c) (hc : c ∈ z.old ++ z.fresh) : Cycle R c := by
    rw [← erase_cycle,er]
    exact ok.allCycles c hc
  have inst : z.Instance R := by
    refine ⟨?_,positive_expand shape.positive g,valid,?_,fun c h => all c (List.mem_append_right _ h),?_⟩
    · rw [ok.order,← shape.shape,erase_length,show R.length = T.length+3 from expand_length g]
    · intro c h
      refine ⟨all c (List.mem_append_left _ h),?_⟩
      obtain ⟨q,hq,rfl,eq⟩ := ok.old c h
      have old := ok.before q hq
      rw [← shape.shape,erase_cycle] at old
      rw [eq,shape.classify q hq,spread_cost g old.bounds]
    · obtain ⟨I,cy,head,low⟩ := new
      have search : covers (erase R) z.fresh = true := by rw [er]; exact ok.full
      obtain ⟨q,m,perm⟩ := covers_sound search ((erase_circuit ..).mpr cy)
        (by rw [erase_length]; exact head)
      exact ⟨q,m,by rw [← mass_perm R perm]; exact low⟩
  obtain ⟨F,fm,cls⟩ := Plan.outcomes solved inst
  refine ⟨F,fm,er,valid,inst.positive,?_⟩
  intro c h
  change c ∈ F ↔ _
  rcases List.mem_append.mp h with hc|hc
  · exact (ok.outcome F fm c hc).trans (inst.inherited c hc).2
  · exact cls c hc

def inspect (D : Pattern) (k i j : Nat) (z : Plan)
    (p q : List (Band × Band)) : Bool :=
  z.n == D.rows.length+3 &&
  verified D.rows D.family p &&
  z.old.all (fun c => D.family.any (fun a =>
    c == spread i j a && (z.low.contains c == D.small.contains a))) &&
  verified (expand D.rows k i j 0 0 0) (z.old++z.fresh) q &&
  covers (expand D.rows k i j 0 0 0) z.fresh &&
  z.targets.all (fun F =>
    z.old.all (fun c => F.contains c == z.low.contains c))

theorem inspect_sound {D : Pattern} {z : Plan} {p q}
    (h : inspect D k i j z p q = true) : Checks D k i j z := by
  simp only [inspect,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨len,pre⟩,b⟩,post⟩,paths⟩,out⟩ := h
  refine ⟨len,verified_cycles pre,?_,verified_cycles post,paths,?_⟩
  · intro c hc
    obtain ⟨a,m,e,y⟩ := b c hc
    refine ⟨a,m,e,?_⟩
    simp only [← List.contains_iff_mem, y]
  · intro F hF c hc
    rw [← List.contains_iff_mem,← List.contains_iff_mem,out F hF c hc]

end Hobbs.MiddleGraph
