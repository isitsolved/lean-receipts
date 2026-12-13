import D2Gates104

/-! D2 uniform quantifiers. The order of the formal jets is chosen before
their price, and the curve scarcity before the table size and field. -/
namespace Erdos104C4.FourEdge
open Erdos104.OrderDet Cusp Finset UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {K F X Y Z : Type} [Field K] [Field F] {P I : Type*}
    {L : Finset I} {w : I → ℝ} {S : Finset P} {v : P → LocalOrder K}
    {s : Steps L w S 0} {D C δ : ℝ} {H : X → Y → Z → Prop}
    {J : Realization F H} {sl : RealSlice F} {n m k : ℕ}
    {V : Finset Y} {W : Finset Z} {A : Subring K} {ev : A →+* F}
    {f : Local.Fieldwork k H K}


open Link
set_option maxHeartbeats 3000000 in
theorem rare4 [CharZero F] (D₀ : Grid.Split sl) (big : Large F)
    (hδ : 0<δ) {ε : ℝ} (hε : 0<ε) :
    ∃ k₀ : ℕ, 2 < k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ C : ℝ, 0<C →
    ∃ p t N : ℕ, ∃ β : ℝ, 0<p ∧ 0<β ∧
    ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {J : Realization F H} {n : ℕ},
      N ≤ n → Table J sl n → D2.Off J →
    ∀ {K : Type} [Field K] [CharZero K] [Infinite K] {P I : Type*}
      {S : Finset P} {v : P → LocalOrder K} {L : Finset I} {w : I → ℝ} {D : ℝ}
      {s : Steps L w S 0} {ev : K →+* F}
      {α E : Type} {A : Finset α} {M : Finset E} {support : E → Finset α}
      {τ : K ≃+* K} {P₀ : α → K × K} {C₀ : E → K × K}
      {f : Erdos104.A2.Duo α K} {g : Erdos104.A2.Duo E K}
      (fr : Frame A M support P₀ C₀ f g k τ) (l : Seats A M support H),
      Ground l P₀ C₀ ev J → productBound S v → (∀ j∈S, Erdos104C3.constants (v j)) →
      0<D → (∀ i∈L, 0<s.h i) → Local.Rates (linked fr l) S v D (C*D) →
    ∀ (U : Finset X) (V : Finset Y) (W : Finset Z) (G : I → X → Y → Z → Prop),
      Erdos104D1.Clear V J.q t p n → Erdos104D1.Clear W J.r t p n →
      (∀ x, δ*n ≤ (edges H x V W).card) →
      tiny L U V W G β n → Tracked s v (linked fr l) G →
      bill L w U V W G ≤ ε*n^2*D := by
  let e := ε/11
  have he : 0<e := by unfold e;positivity
  have ee : 11*e=ε := by unfold e;ring
  obtain ⟨k₀,N₁,m,h₀,hm,stars⟩ := stars_bound D₀ big he hδ
  refine ⟨k₀,h₀,?_⟩
  intro k kl C hc
  have hk : 2<k := h₀.trans_le kl
  obtain ⟨r₁,N₂,hr₁,pair⟩ := echo_bound D₀ big he
  obtain ⟨r₂,t,N₃,hr₂,flat⟩ := Erdos104D1.diameter D₀ big
    (show 0<e/(10*(1+C)) by positivity)
  obtain ⟨p,r,β,pp,hr,hβ,ad,allow,links⟩ :=
    rates hδ he hc k (max r₁ r₂) (lt_of_lt_of_le hr₁ (le_max_left ..))
  obtain ⟨hr₁',hr₂'⟩ := max_le_iff.mp hr
  have rp := hr₁.trans_le hr₁'
  refine ⟨p,max 6 t,max (max N₁ N₂) (max N₃ (4*p)),β,pp,hβ,?_⟩
  intro X Y Z H J n hn T o K _ _ _ P I S v L w D s ev α E A M support τ P₀ C₀ f g fr l
    view pr units hd hp cost U V W G cq cr minDeg sparse track
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  obtain ⟨j₁,j₂⟩ := max_le_iff.mp h₁
  obtain ⟨j₃,j₄⟩ := max_le_iff.mp h₂
  obtain ⟨a,pa,an,ta,le⟩ := links n j₄
  have ap : 0<a := by linarith
  have rle : r ≤ p := by
    have g : 4*(r:ℝ)^2 ≤ p := le_of_mul_le_mul_right (le.trans_eq an.symm) ap
    have il : 4*r^2 ≤ p := by exact_mod_cast g
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans (by omega)
  let f₀ := linked fr l
  have v₀ : Local.Base (ambient ev) f₀ J := ground fr view
  have co := coarseWidth s pr hp T cost hd.le hc.le pp pa an ev
    (fun x => positions (v₀.first x)) (fun x => positions (v₀.second x))
    (fun x => positions (v₀.third x))
    (cq.down (le_max_left ..) le_rfl) (cr.down (le_max_left ..) le_rfl) U
  have cost₁ := coldCost s sparse _ co hβ.le hd.le ad
  have feePQ := pair j₂ hr₁' T.rot.rot s f₀.p f₀.q hd pr
    v₀.first v₀.second cost.first cost.second U V
  have feeRP := pair j₂ hr₁' T.rot s f₀.r f₀.p hd pr
    v₀.third v₀.first cost.third cost.first W U
  have feeQR : Echo L w H V W (still s v f₀) r n (e*n^2*D) := by
    intro R act few sub
    have z : 0<D+C*D := by positivity
    have h := flat (s:=scaled s) j₃ T o fr l view pr units (by omega) z
      (fun _ hi => div_pos (hp _ hi) (by norm_num)) cost V W R act
      (cq.down (le_max_right ..) (hr₂'.trans rle))
      (cr.down (le_max_right ..) (hr₂'.trans rle))
      (few.weak hr₂' fun _ _ _ _ => id) sub
    rw [total_deci,div_le_iff₀ (by norm_num : (0:ℝ)<10)] at h
    refine h.trans_eq ?_
    have cp : 0 < 1+C := by positivity
    field_simp
  have c₃ := stars k kl j₁ T o (by linarith) s f₀ hd pr units hp v₀ cost U V W
  exact (settle s pr hp T o v₀ cost hd.le hc.le ta minDeg (by omega) ap rp le he hm allow
    cost₁ feePQ feeRP feeQR c₃ track).trans_eq (by rw [ee])

end
end Erdos104C4.FourEdge
#print axioms Erdos104C4.FourEdge.rare4
