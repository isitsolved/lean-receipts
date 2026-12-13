import CapHJAv101

noncomputable section
open Classical Combinatorics
namespace CapHJ101
local instance (priority := 4000) hjdec (X : Type) : DecidableEq X := fun a b => Classical.propDecidable (a = b)
variable {A B C I J T D X Y : Type}

def forced (A : Type) [Fintype A] (Good : {I : Type} → ((I → A) → Prop) → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ I : Type, ∃ _ : Fintype I, ∀ P : (I → A) → Prop, δ ≤ dens P → Good P

def lineSet (P : (I → A) → Prop) := ∃ l : Combinatorics.Line A I, ∀ a, P (l a)

def contains (D : Type) (P : (I → A) → Prop) := ∃ S : Cube D A I, ∀ x, P (S x)
def containsOld (D : Type) (P : (I → Option A) → Prop) :=
  ∃ S : Cube D (Option A) I, ∀ x : D → A, P (S (filled x))

def DHJ (A : Type) [Fintype A] := forced A lineSet

theorem av_dims [Fintype I] [Fintype J] [Fintype A]
    (u : (I ⊕ J → A) → ℝ) :
    av u = av (fun x => av (fun y => u (Sum.elim x y))) := by
  convert av_words u using 1
  congr 1
  exact Subsingleton.elim _ _

def join (l : Line A I) (X : Cube D A J) : Cube (Unit ⊕ D) A (I ⊕ J) where
  idxFun := Sum.elim
    (fun i => (l.toSubspaceUnit.idxFun i).map id Sum.inl)
    (fun j => (X.idxFun j).map id Sum.inr)
  proper e := by
    rcases e with u|d
    · obtain ⟨i,hi⟩ := l.toSubspaceUnit.proper u
      exact ⟨.inl i, by simp [hi]⟩
    · obtain ⟨j,hj⟩ := X.proper d
      exact ⟨.inr j, by simp [hj]⟩

theorem join_apply (l : Line A I) (X : Cube D A J) (x : Unit ⊕ D → A) :
    join l X x = Sum.elim (l (x (.inl ()))) (X (x ∘ Sum.inr)) := by
  funext i
  rcases i with i|j
  · simp only [join, Subspace.apply_def, Sum.elim_inl, Line.toSubspaceUnit, Line.apply_def]
    cases l.idxFun i <;> rfl
  · simp only [join, Subspace.apply_def, Sum.elim_inr]
    cases X.idxFun j <;> rfl

def permute (e : D ≃ I) : Cube D A I :=
  ⟨fun i => .inr (e.symm i), fun d => ⟨e d, by simp⟩⟩

theorem lines_in_many [Fintype A] [Nonempty A] [Fintype I] [Fintype Y] [Nonempty Y]
    (f : (I → A) → Y → Prop) {δ : ℝ} (hδ : 0 < δ)
    (hi : ∀ P : (I → A) → Prop, δ / 2 ≤ dens P → lineSet P)
    (h : δ ≤ av (fun x => dens (f x))) :
    ∃ l : Line A I, (δ / 2) / (Fintype.card (Line A I) : ℝ) ≤
      dens (fun y => ∀ a, f (l a) y) := by
  let g := fun y => dens (fun x => f x y)
  have hm : δ ≤ av g := by
    unfold g dens
    rw [av_swap]
    exact h
  have hn : δ / 2 ≤ dens (fun y => δ / 2 ≤ g y) := by
    apply le_trans _ (av_threshold g (fun y => (dens_bounds _).2) (half_pos hδ).le)
    linarith
  have hn' : ∃ y, δ / 2 ≤ g y := by
    obtain ⟨y, hy⟩ := av_pick g
    exact ⟨y, by linarith⟩
  have ha (y) (hy : δ / 2 ≤ g y) : ∃ l : Line A I, ∀ a, f (l a) y :=
    hi (fun x => f x y) hy
  let _ : Nonempty (Line A I) := ⟨(ha _ hn'.choose_spec).choose⟩
  obtain ⟨l,hl⟩ := dens_cover (fun y => δ / 2 ≤ g y) (fun l : Line A I => fun y => ∀ a, f (l a) y) ha
  exact ⟨l, (div_le_div_of_nonneg_right hn (by positivity)).trans hl⟩

theorem many_aux [Fintype A] [Nonempty A] (h : DHJ A) (n : ℕ) :
    ∃ D : Type, ∃ _ : Fintype D, Fintype.card D = n ∧
      forced A (fun {_} => contains D) := by
  induction n with
  | zero =>
    refine ⟨Empty, inferInstance, by simp, fun δ hδ => ⟨Empty, inferInstance, fun P hP => ?_⟩⟩
    obtain ⟨x,hx⟩ := av_pick (fun y => bit (P y))
    have hp : P x := by
      by_contra hh
      rw [show bit (P x) = 0 from if_neg hh] at hx
      exact (lt_of_lt_of_le hδ (hP.trans hx)).false
    exact ⟨full _ _, fun y => (Subsingleton.elim x (full _ _ y) : x = full Empty A y) ▸ hp⟩
  | succ n ih =>
    obtain ⟨D, fd, hd, hD⟩ := ih
    refine ⟨Unit ⊕ D, inferInstance, by simp [hd, Nat.add_comm], fun δ hδ => ?_⟩
    obtain ⟨I, fi, hi⟩ := h (δ/2) (half_pos hδ)
    by_cases hC : Nonempty (Line A I)
    · obtain ⟨J, fj, hj⟩ := hD ((δ/2) / (Fintype.card (Line A I) : ℝ)) (by positivity)
      refine ⟨I ⊕ J, inferInstance, fun P hP => ?_⟩
      unfold dens at hP
      rw [av_dims] at hP
      obtain ⟨l, hl⟩ := lines_in_many (fun x y => P (Sum.elim x y)) hδ hi hP
      obtain ⟨X,hX⟩ := hj _ hl
      refine ⟨join l X, fun x => ?_⟩
      rw [join_apply]
      exact hX _ _
    · refine ⟨I, fi, fun P hP => ?_⟩
      obtain ⟨l,_⟩ := hi P (by linarith)
      exact (hC ⟨l⟩).elim

theorem many [Fintype A] [Nonempty A] (h : DHJ A) (D : Type) [Fintype D] :
    forced A (fun {_} => contains D) := by
  obtain ⟨I, fi, hi, hI⟩ := many_aux h (Fintype.card D)
  intro δ hδ
  obtain ⟨J, fj, hJ⟩ := hI δ hδ
  refine ⟨J, fj, fun P hP => ?_⟩
  obtain ⟨S, hS⟩ := hJ P hP
  let e := Fintype.equivOfCardEq hi.symm
  exact ⟨comp S (permute e), fun x => by rw [comp_apply]; exact hS _⟩

def inherited (A : Type) (G : {I : Type} → ((I → A) → Prop) → Prop) : Prop :=
  ∀ {I J : Type} (S : Cube I A J) (P : (J → A) → Prop), G (fun x => P (S x)) → G P

def possible (A : Type) [Fintype A] (G : {I : Type} → ((I → A) → Prop) → Prop) (r : ℝ) :=
  ∀ I : Type, ∀ _ : Fintype I, ∃ P : (I → A) → Prop, ¬G P ∧ r ≤ dens P

def peak (A : Type) [Fintype A] (G : {I : Type} → ((I → A) → Prop) → Prop) (r : ℝ) :=
  (∀ ε : ℝ, 0 < ε → possible A G (r - ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ J : Type, ∃ _ : Fintype J,
      ∀ P : (J → A) → Prop, ¬G P → dens P ≤ r + ε)

theorem peak_of_not_forced [Fintype A] [Nonempty A]
    {G : {I : Type} → ((I → A) → Prop) → Prop} (hf : ¬forced A G) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ peak A G δ := by
  unfold forced at hf
  push Not at hf
  obtain ⟨d, hd, hx⟩ := hf
  let s : Set ℝ := {r | possible A G r}
  have hm : d ∈ s := by
    intro I fi
    obtain ⟨P, hp, h⟩ := hx I fi
    exact ⟨P,h,hp⟩
  have bd : ∀ r ∈ s, r ≤ 1 := by
    intro r hr
    obtain ⟨P, _, h⟩ := hr Unit inferInstance
    exact h.trans (dens_bounds P).2
  have hb : BddAbove s := ⟨1, bd⟩
  have hs : s.Nonempty := ⟨d,hm⟩
  refine ⟨sSup s, lt_of_lt_of_le hd (le_csSup hb hm), csSup_le hs bd, ?_, ?_⟩
  · intro ε hε I fi
    obtain ⟨r, hr, hk⟩ := exists_lt_of_lt_csSup hs (sub_lt_self _ hε)
    obtain ⟨P,hp,h⟩ := hr I fi
    exact ⟨P,hp,hk.le.trans h⟩
  · intro ε hε
    by_contra h
    push Not at h
    have hh : sSup s + ε ∈ s := by
      intro J fj
      obtain ⟨P,hp,h⟩ := h J fj
      exact ⟨P,hp,h.le⟩
    exact not_le.mpr (lt_add_of_pos_right _ hε) (le_csSup hb hh)

theorem peak_fibers [Fintype A] [Nonempty A]
    {G : {I : Type} → ((I → A) → Prop) → Prop} (her : inherited A G)
    {δ : ℝ} (hp : peak A G δ) (I : Type) [Fintype I] {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Type, ∃ _ : Fintype J, ∃ P : (I ⊕ J → A) → Prop,
      ¬G P ∧ ∀ x, δ - ε ≤ dens (fun y => P (Sum.elim x y)) := by
  let c := (Fintype.card (I → A) : ℝ)
  have hc : 0 < c := by unfold c; positivity
  let d := ε / (2 * c)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨J, fj, hJ⟩ := hp.2 d hd
  obtain ⟨P, hP, hu⟩ := hp.1 d hd (I ⊕ J) inferInstance
  refine ⟨J, fj, P, hP, ?_⟩
  let f := fun x : I → A => dens (fun y : J → A => P (Sum.elim x y))
  have hf : ∀ x, f x ≤ δ + d := by
    intro x
    refine hJ _ (fun h => hP (her (sectionR x) P ?_))
    simp only [sectionR_apply]
    exact h
  unfold dens at hu
  rw [av_dims] at hu
  change δ - d ≤ av f at hu
  have hh : (δ + d - av f) * c ≤ ε := calc
    _ ≤ (2 * d) * c := mul_le_mul_of_nonneg_right (by linarith) hc.le
    _ = ε := by
      rw [mul_comm 2, mul_assoc]
      exact div_mul_cancel₀ ε (by positivity)
  intro x
  exact (sub_le_sub_left (show ε - d ≤ ε from sub_le_self _ hd.le) δ).trans
    (by linarith [av_close f hf hh x] : δ - (ε - d) ≤ f x)

theorem lineSet_inherited (A : Type) : inherited A lineSet := by
  intro I J S P h
  obtain ⟨l, hl⟩ := h
  exact ⟨lineComp S l, fun a => by rw [lineComp_apply]; exact hl a⟩

theorem old_inherited (A D : Type) : inherited (Option A) (fun {_} => containsOld D) := by
  intro I J S P h
  obtain ⟨l, hl⟩ := h
  exact ⟨comp S l, fun a => by rw [comp_apply]; exact hl a⟩

theorem old [Fintype A] [Nonempty A] (h : DHJ A) (D : Type) [Fintype D] :
    forced (Option A) (fun {_} => containsOld D) := by
  by_contra hf
  obtain ⟨δ, hδ, _, hp⟩ := peak_of_not_forced hf
  obtain ⟨I, fi, hI⟩ := many h D (δ/2) (half_pos hδ)
  obtain ⟨J, fj, P, hP, hh⟩ := peak_fibers (old_inherited _ _) hp I (half_pos hδ)
  let f := fun y : J → Option A => dens (fun x : I → A => P (Sum.elim (filled x) y))
  have hm : δ/2 ≤ av f := by
    unfold f dens
    rw [av_swap]
    refine av_lower fun x => ?_
    exact (show δ/2 ≤ δ - δ/2 by linarith).trans (hh (filled x))
  obtain ⟨y, hy⟩ := av_pick f
  obtain ⟨S, hS⟩ := hI _ (hm.trans hy)
  apply hP
  refine ⟨comp (sectionL y) (up S), fun x => ?_⟩
  rw [comp_apply, up_filled, sectionL_apply]
  exact hS x

end CapHJ101

