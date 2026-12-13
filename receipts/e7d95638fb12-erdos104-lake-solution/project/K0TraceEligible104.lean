import K0TraceNames104

/-! Unelaborated. A single positive window pair suffices to put both
endpoint labels in the finite name sets, with strict fees unconditioned
on that window. The same witness is used in all four orientations. -/
namespace Erdos104C4.Bridge.Dial.Final
open Erdos104 Erdos104.A1 Erdos104.Anchor Erdos104.Sampling Erdos104.Sandwich
open Erdos104.OrderDet UnitCircleNetwork.Chords Filter Topology Finset
open Link UnitCircleNetwork UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {sl : RealSlice ℂ} {γ c : ℝ} {τ : ℕ → ℕ} {a : Schedule sl γ c τ}

variable (U : Ultrafilter ℕ) (n : ℕ → Trace a) (k : Key n)
abbrev acting := Active U (σ n) (v n) (m n) (h n) a.t (Z n) (Y n) (Z n) (Y n) k
abbrev inBox := PairBox U (v n) (m n) (h n) k.1 a.t (Z n) (Y n) (Z n) (Y n)
abbrev nearQ (q : Space (W n)) :=
  around U (v n) (m n) (h n) k.1 (Sandwich.lift (Z n) q) (Sandwich.lift (Y n) q) (Z n) (Y n)
abbrev farQ (q : Space (W n)) :=
  across U (v n) (m n) (h n) k.1 (Sandwich.lift (Z n) q) (Sandwich.lift (Y n) q) (Z n) (Y n)

theorem cap_pos (n : ℕ → Trace a) : 0 < 1/γ^2 := one_div_pos.mpr (pow_pos (n 0).D.pos 2)

variable {U n k} {q : Space (W n)} {i j : State n}

theorem turn {f g : ∀ i, T n i → W n i}
    (u : 0 < Sandwich.mass U (prob n) (Sandwich.records f g (nearQ U n k q) (farQ U n k q))) :
    0 < Sandwich.mass U (prob n) (Sandwich.records f g
      (around U (v n) (-m n) (h n) (-k.1) (Sandwich.lift (Y n) q) (Sandwich.lift (Z n) q) (Y n) (Z n))
      (across U (v n) (-m n) (h n) (-k.1) (Sandwich.lift (Y n) q) (Sandwich.lift (Z n) q) (Y n) (Z n))) := by
  apply u.trans_le
  apply Sandwich.mono
  intro e he
  refine ⟨⟨he.1.2,?_⟩,Coarse.axes he.2⟩
  simp only [neg_neg]
  exact he.1.1

theorem from_first (z : Four U n) (free : U.toFilter ≤ atTop)
    (here : zone U n k q = k.2)
    (hcell : 0 < Sandwich.mass U (μ n) (fiber (state U n k) (state U n k q)))
    (p : 0 < Sandwich.mass U (σ n) (rect (nearQ U n k q) (farQ U n k q))) :
    Approved U n k q := by
  let : ∀ i, Nonempty (W n i) := labels n
  let : ∀ i, Nonempty (T n i) := rows n
  have pos := positive U n
  have g : Sandwich.Good U (μ n) (nearQ U n k q) := around_good free pos
  have d : Sandwich.Good U (ν n) (farQ U n k q) := across_good free pos
  have u := p.trans_eq (records_transfer z.dom (cap_pos n) z.paired g d).symm
  rw [state,fine_eq] at hcell
  exact ⟨here,z.forward.strict free pos u,z.axes.strict free pos (turn u),
    hcell.trans_le (Sandwich.mono U (μ n) Set.inter_subset_left),
    hcell.trans_le (Sandwich.mono U (μ n) Set.inter_subset_right)⟩

theorem from_second (z : Four U n) (free : U.toFilter ≤ atTop)
    (here : zone U n k q = k.2)
    (hcell : 0 < Sandwich.mass U (ν n) (fiber (state U n k) (state U n k q)))
    (p : 0 < Sandwich.mass U (σ n) (rect (farQ U n k q) (nearQ U n k q))) :
    Approved U n k q := by
  let : ∀ i, Nonempty (W n i) := labels n
  let : ∀ i, Nonempty (T n i) := rows n
  have pos := positive U n
  have g : Sandwich.Good U (μ n) (farQ U n k q) := across_good free pos
  have d : Sandwich.Good U (ν n) (nearQ U n k q) := around_good free pos
  have u := p.trans_eq (records_transfer z.dom (cap_pos n) z.paired g d).symm
  have u' : 0 < Sandwich.mass U (prob n) (Sandwich.records (G n) (F n) (nearQ U n k q) (farQ U n k q)) := by
    unfold Sandwich.records at u ⊢
    rw [Set.inter_comm]
    exact u
  rw [state,fine_eq] at hcell
  refine ⟨here,z.reverse.strict free pos u',z.both.strict free pos (turn u'),?_,?_⟩
  · unfold ax nameX
    rw [z.forward.same]
    exact hcell.trans_le (Sandwich.mono U (ν n) Set.inter_subset_left)
  unfold ay nameY
  rw [z.axes.same]
  exact hcell.trans_le (Sandwich.mono U (ν n) Set.inter_subset_right)

theorem eligible (z : Four U n) (free : U.toFilter ≤ atTop) (g : acting U n k i j) :
    (∃ q, Approved U n k q ∧ state U n k q = i) ∧
    (∃ r, Approved U n k r ∧ state U n k r = j) := by
  let : ∀ i, Nonempty (W n i) := labels n
  let : ∀ i, Nonempty (T n i) := rows n
  have pos := positive U n
  obtain ⟨b,w,u,vv⟩ := Active.realize g
  let q := Sandwich.lift (Sandwich.fst (W n) (W n)) b
  let r := Sandwich.lift (Sandwich.snd (W n) (W n)) b
  change state U n k q = i at u
  change state U n k r = j at vv
  subst i j
  change 0 < Sandwich.mass U (σ n) (win U n k ∩ inBox U n k (state U n k q) (state U n k r)) at g
  have l : 0 < Sandwich.mass U (μ n) (fiber (state U n k) (state U n k q)) := by
    apply part_positive (H:=win U n k) z.dom (cap_pos n) (fine_good free pos _)
    exact g.trans_le (Sandwich.mono U (σ n) (fun _ h => ⟨h.1,h.2.1⟩))
  have l' : 0 < Sandwich.mass U (ν n) (fiber (state U n k) (state U n k r)) := by
    apply part_positive' (H:=win U n k) z.dom (cap_pos n) (fine_good free pos _)
    exact g.trans_le (Sandwich.mono U (σ n) (fun _ h => ⟨h.1,h.2.2⟩))
  have chords {e} (he : e ∈ win U n k) :=
    coarse_hit (v:=v n) (m:=m n) (h:=h n) (P:=Z n) (Q:=Y n) (R:=Z n) (S:=Y n)
      (a:=k.1) (H:=win U n k) Set.inter_subset_left he
  refine ⟨⟨q,from_first z free w.2.1 l (g.trans_le (Sandwich.mono U (σ n) ?_)),rfl⟩,
    ⟨r,from_second z free w.2.2 l' (g.trans_le (Sandwich.mono U (σ n) ?_)),rfl⟩⟩
  · rintro x ⟨hx,hq,_⟩
    have b := fine_around (v:=v n) (m:=m n) (P:=Z n) (Q:=Y n) (a:=k.1) (t:=a.t)
      (i:=Sandwich.lift (Sandwich.fst (W n) (W n)) x) (j:=q) pos a.lower.le hq
    exact ⟨b,(chords hx).move pos (b.1.swap pos) (b.2.swap pos)⟩
  rintro x ⟨hx,_,hr⟩
  have b := fine_around (v:=v n) (m:=m n) (P:=Z n) (Q:=Y n) (a:=k.1) (t:=a.t)
    (i:=Sandwich.lift (Sandwich.snd (W n) (W n)) x) (j:=r) pos a.lower.le hr
  exact ⟨((chords hx).flip pos).move pos (b.1.swap pos) (b.2.swap pos),b⟩

theorem choose_pair (z : Four U n) (free : U.toFilter ≤ atTop) (tr : TrivialInts U (v n))
    {H : Set (Space (ProdSeq (W n) (W n)))} (good : Sandwich.Good U (σ n) H)
    (pos : 0 < Sandwich.mass U (σ n) H) (inc : H ⊆ win U n k) :
    ∃ i j, 0 < Sandwich.mass U (σ n) (H ∩ inBox U n k i j) := by
  let : ∀ i, Nonempty (W n i) := labels n
  let : ∀ i, Nonempty (T n i) := rows n
  have two : ∀ᶠ i in U.toFilter, ¬(v n i).inside 0 2 := by
    simpa only [Nat.cast_ofNat] using tr 2 (by decide)
  exact z.forward.active z.reverse free (positive U n) two a.lower.le a.upper
    z.dom (cap_pos n) z.paired good pos inc

theorem get_names (z : Four U n) (free : U.toFilter ≤ atTop)
    (tr : TrivialInts U (v n)) (live : 0 < demand U n k) : Nonempty (Names U n k) := by
  let : ∀ i, Nonempty (W n i) := labels n
  have ok : Sandwich.Good U (σ n) (win U n k) :=
    Window.good free (positive U n) z.dom (cap_pos n) _
  obtain ⟨i,j,p⟩ := choose_pair (k:=k) z free tr ok live Set.Subset.rfl
  obtain ⟨q,b,_⟩ := (eligible (k:=k) (i:=i) (j:=j) z free p).1
  exact names free z b

end
end Erdos104C4.Bridge.Dial.Final

