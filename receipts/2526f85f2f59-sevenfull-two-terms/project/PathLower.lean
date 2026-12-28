import PathReversal
import PathGenerating
import PathThreshold
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ASMPath
open Finset
set_option maxHeartbeats 3000000
variable {N A B : ℕ} {m : ℤ} {p : ℕ → V} {w : ℕ → Bool}

def Alternating (N : ℕ) (w : ℕ → Bool) := ∀ i, i+1 < N → w (i+1) = !(w i)

theorem alternating_short (hw : Alternating N w) {i j : ℕ} {s : Bool}
    (h : Flat w i j s) (hij : i < j) (hj : j ≤ N) : i+1 = j := by
  by_contra he
  have e := hw i (by omega)
  rw [h (i+1) (by omega) (by omega),h i (by omega) hij] at e
  cases s <;> contradiction

theorem alternating_adjacent (hw : Alternating N w) (hp : Embedded N m w p)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hn : p i ≠ p j) (h : LEp (p i) (p j)) :
    Adjacent i j := by
  have neq : i ≠ j := by intro he; exact hn (by rw [he])
  by_cases hlt : i < j
  · exact Or.inl (alternating_short hw ((hp.induced i j hlt hj true).mp h) hlt hj)
  · exact Or.inr (alternating_short hw
      ((hp.induced j i (by omega) hi false).mp h) (by omega) hi)

theorem alternating_ranks (hw : Alternating N w) (hp : Embedded N m w p) (hn : 0 < N) :
    ∃ A B : ℕ, 1 ≤ A ∧ m = (A:ℤ)+B ∧
      ∀ i, i ≤ N → rank (p i) = B ∨ rank (p i) = (B:ℤ)+1 := by
  let b := rank (p 0) - if w 0 then 0 else 1
  have step (i : ℕ) (hi : i < N) :
      rank (p (i+1)) = rank (p i) + (if w i then 1 else -1) := by
    obtain ⟨c,h⟩ := cover hp i hi
    rw [h]
    cases c <;> cases w i <;> simp [rank,move,offset] <;> omega
  have bound (i : ℕ) (hi : i < N) :
      rank (p i) = b + if w i then 0 else 1 := by
    induction i with
    | zero => simp [b]
    | succ i ih =>
      rw [step i (by omega),hw i hi,ih (by omega)]
      cases w i <;> simp
  have hb : 0 ≤ b ∧ b < m := by
    have h₀ := hp.valid 0 (by omega)
    have h₁ := hp.valid 1 hn
    have h := step 0 hn
    simp only [rank,Valid,mass,b] at h h₀ h₁ ⊢
    cases e : w 0 <;> simp [e] at h ⊢ <;> omega
  refine ⟨(m-b).toNat,b.toNat,by omega,by omega,?_⟩
  intro i hi
  cases i with
  | zero =>
    rw [bound 0 hn]
    split <;> omega
  | succ i =>
    rw [step i hi,bound i hi]
    split <;> omega

def lower (A B : ℕ) (a b : ℕ) : V := ⟨a,b,(B:ℤ)-b,(A:ℤ)-a⟩

def grid (A B : ℕ) : Finset V :=
  (univ.image (fun t : Fin (A+1) × Fin (B+1) => lower A B t.1 t.2)) ∪
  (univ.image (fun t : Fin A × Fin (B+2) => lower (A-1) (B+1) t.1 t.2))

theorem grid_card (A B : ℕ) : (grid A B).card ≤ (A+1)*(B+1)+A*(B+2) := by
  unfold grid
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add card_image_le card_image_le).trans ?_
  simp

theorem in_grid {x : V} (hx : Valid ((A:ℤ)+B) x)
    (hr : rank x = B ∨ rank x = (B:ℤ)+1) : x ∈ grid A B := by
  simp only [Valid,mass,rank] at hx hr
  apply mem_union.mpr
  rcases hr with h|h
  · left
    refine mem_image.mpr ⟨(⟨x.a.toNat,by omega⟩,⟨x.b.toNat,by omega⟩),mem_univ _,?_⟩
    apply ASMPath.ext <;> simp only [lower] <;> omega
  · right
    refine mem_image.mpr ⟨(⟨x.a.toNat,by omega⟩,⟨x.b.toNat,by omega⟩),mem_univ _,?_⟩
    apply ASMPath.ext <;> simp only [lower] <;> omega

abbrev GridEdge (A B : ℕ) := (Fin A × Fin (B+1)) × Color

def sourceA : Color → ℕ
  | .ab | .ac => 1
  | .db | .dc => 0

def lo (e : GridEdge A B) := lower A B (e.1.1.val + sourceA e.2) e.1.2.val

def hi (e : GridEdge A B) := move true e.2 1 (lo e)

theorem edge_props (e : GridEdge A B) :
    lo e ∈ grid A B ∧ hi e ∈ grid A B ∧ rank (lo e) = B ∧
    rank (hi e) = (B:ℤ)+1 ∧ LEp (lo e) (hi e) := by
  obtain ⟨⟨a,b⟩,c⟩ := e
  have ha := a.isLt
  have hb := b.isLt
  refine ⟨in_grid ?_ ?_,in_grid ?_ ?_,?_,?_,move_goes true _ _ 1 (by omega)⟩
  all_goals cases c <;> simp only [lo,hi,lower,sourceA,move,offset,Valid,mass,rank,if_true] <;> omega

theorem lo_unique {e f : GridEdge A B} (hc : e.2=f.2) (he : lo e = lo f) : e=f := by
  have ha := congrArg V.a he
  have hb := congrArg V.b he
  simp only [lo,lower,hc] at ha hb
  exact Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) hc

theorem hi_unique {e f : GridEdge A B} (hc : e.2=f.2) (he : hi e = hi f) : e=f := by
  apply lo_unique hc
  unfold hi at he
  rw [hc] at he
  have inv (c : Color) (x : V) : move false c 1 (move true c 1 x) = x := by
    cases c <;> apply ASMPath.ext <;> simp [move,offset]
  exact (inv _ _).symm.trans ((congrArg (move false f.2 1) he).trans (inv _ _))

theorem edge_unique {e f : GridEdge A B} (hl : lo e = lo f) (hh : hi e = hi f) : e=f := by
  unfold hi at hh
  rw [hl] at hh
  exact lo_unique (same_move _ _ _ _ hh) hl

def seen (N : ℕ) (p : ℕ → V) : Finset V := univ.image fun i : Fin (N+1) => p i.val

def missing (N A B : ℕ) (p : ℕ → V) := grid A B \ seen N p

abbrev Slot (N A B : ℕ) (p : ℕ → V) := Fin N ⊕ (↥(missing N A B p) × Color)

/-- An edge either occurs as a step, or it has a missing endpoint.
The endpoint and transfer color determine the edge uniquely. -/
def Occupies (e : GridEdge A B) (s : Slot N A B p) : Prop :=
  match s with
  | .inl i => (lo e = p i ∧ hi e = p (i.val+1)) ∨ (hi e = p i ∧ lo e = p (i.val+1))
  | .inr t => e.2 = t.2 ∧ (lo e = t.1.val ∨ hi e = t.1.val)

theorem occupies_unique {e f : GridEdge A B} {s : Slot N A B p}
    (he : Occupies e s) (hf : Occupies f s) : e=f := by
  have bad (x y : GridEdge A B) (h : lo x = hi y) : False := by
    have hh := congrArg rank h
    rw [(edge_props x).2.2.1,(edge_props y).2.2.2.1] at hh
    omega
  cases s with
  | inl i =>
    rcases he with ⟨a,b⟩|⟨a,b⟩ <;> rcases hf with ⟨c,d⟩|⟨c,d⟩
    · exact edge_unique (a.trans c.symm) (b.trans d.symm)
    · exact False.elim (bad e f (a.trans c.symm))
    · exact False.elim (bad f e (c.trans a.symm))
    · exact edge_unique (b.trans d.symm) (a.trans c.symm)
  | inr t =>
    obtain ⟨ce,he⟩ := he
    obtain ⟨cf,hf⟩ := hf
    have c := ce.trans cf.symm
    rcases he with a|a <;> rcases hf with b|b
    · exact lo_unique c (a.trans b.symm)
    · exact False.elim (bad e f (a.trans b.symm))
    · exact False.elim (bad f e (b.trans a.symm))
    · exact hi_unique c (a.trans b.symm)

theorem occupies_slot (hw : Alternating N w) (hp : Embedded N m w p) (e : GridEdge A B) :
    ∃ s : Slot N A B p, Occupies e s := by
  obtain ⟨hl,hh,h₁,h₂,hg⟩ := edge_props e
  by_cases l : lo e ∈ seen N p
  · by_cases h : hi e ∈ seen N p
    · obtain ⟨i,_,ei⟩ := mem_image.mp l
      obtain ⟨j,_,ej⟩ := mem_image.mp h
      have a : Adjacent i.val j.val := by
        apply alternating_adjacent hw hp (by omega) (by omega)
        · rw [ei,ej]
          intro en
          rw [en,h₂] at h₁
          omega
        · rw [ei,ej]
          exact hg
      rcases a with a|a
      · exact ⟨.inl ⟨i.val,by omega⟩,Or.inl ⟨ei.symm,by simp only [a,ej]⟩⟩
      · exact ⟨.inl ⟨j.val,by omega⟩,Or.inr ⟨ej.symm,by simp only [a,ei]⟩⟩
    · exact ⟨.inr (⟨hi e,mem_sdiff.mpr ⟨hh,h⟩⟩,e.2),rfl,Or.inr rfl⟩
  · exact ⟨.inr (⟨lo e,mem_sdiff.mpr ⟨hl,l⟩⟩,e.2),rfl,Or.inl rfl⟩

theorem color_count : Fintype.card Color = 4 := by decide

theorem edge_count (hw : Alternating N w) (hp : Embedded N m w p) (A B : ℕ) :
    A * (B+1) * 4 ≤ N + (missing N A B p).card * 4 := by
  classical
  let f : GridEdge A B → Slot N A B p :=
    fun e => Classical.choose (occupies_slot hw hp e)
  have hf (e) : Occupies e (f e) := Classical.choose_spec (occupies_slot hw hp e)
  have hi : Function.Injective f := by
    intro e e' h
    exact occupies_unique (hf e) (by rw [h]; exact hf e')
  simpa only [GridEdge,Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,color_count] using Fintype.card_le_of_injective f hi

theorem alternating_lower_square (hw : Alternating N w) (hp : Embedded N m w p) (hn : 0<N) :
    3 * ((N:ℤ)+1) + 5 ≤ (m+3)^2 := by
  obtain ⟨A,B,_,hm,hr⟩ := alternating_ranks hw hp hn
  have hsub : seen N p ⊆ grid A B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    apply in_grid _ (hr _ (by omega))
    rw [←hm]
    exact hp.valid _ (by omega)
  have hcard : (seen N p).card = N+1 := by
    have hi : Function.Injective (fun i : Fin (N+1) => p i.val) := by
      intro i j he
      exact Fin.ext (path_injective hp (by omega) (by omega) he)
    rw [seen,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  have hmiss : (missing N A B p).card + (N+1) ≤ (A+1)*(B+1)+A*(B+2) := by
    rw [missing,← hcard,card_sdiff_add_card_eq_card hsub]
    exact grid_card A B
  have he := edge_count hw hp A B
  have hm' : ((missing N A B p).card:ℤ) + ((N:ℤ)+1) ≤
      ((A:ℤ)+1)*(B+1)+A*(B+2) := by exact_mod_cast hmiss
  have he' : (A:ℤ) * (B+1) * 4 ≤ N + ((missing N A B p).card:ℤ)*4 := by
    exact_mod_cast he
  rw [hm]
  nlinarith only [hm',he',sq_nonneg ((A:ℤ)+1-(B+2))]

#print axioms alternating_lower_square
end ASMPath

