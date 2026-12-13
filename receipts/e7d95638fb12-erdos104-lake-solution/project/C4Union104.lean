import C4Bill104

/-! C4 sparse contact union including the actual analytic star price. -/

namespace Erdos104C4
open Finset Erdos104.OrderDet UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.T4.QE.Velocity UnitCircleNetwork.T4.QE.Packets

noncomputable section
open scoped Classical

variable {K F X Y Z : Type} [Field K] [Field F] [CharZero F] {A : Subring K}
    {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {B : ℝ}
    {L : Finset I} {w : I → ℝ} {sl : RealSlice F} {H : X → Y → Z → Prop}
    {J : Realization F H} {n : ℕ}
    {s : Steps L w S B} {ev : A →+* F} {R : I → Y → Z → Prop}
    {U : Finset X} {V : Finset Y} {W : Finset Z}


variable {d : ℕ}

abbrev gated (H : X → Y → Z → Prop) (G A : I → Y → Z → Prop) :=
  fun i x y z => H x y z ∧ G i y z ∧ A i y z

def Sheet.narrow {f : Y → Pt F} {g : Z → Pt F} {R' : I → Y → Z → Prop}
    (q : Sheet s v ev R f g) (sub : ∀ i ∈ L, ∀ y z, R' i y z → R i y z) :
    Sheet s v ev R' f g :=
  { q with touch := fun i hi y z h => q.touch i hi y z (sub i hi y z h) }

theorem hit_bound {b : ℝ} {G : I → Y → Z → Prop}
    (lat : Latin H) (pos : ∀ i ∈ L, 0 ≤ w i) (sp : FewNeighbors L V W G d n)
    (bound : ∀ T : I → Y → Z → Prop, active L H T → FewNeighbors L V W T d n →
      (∀ i ∈ L, ∀ y z, T i y z → R i y z) → total L w V W T ≤ b) :
    bill L w U V W (gated H G R) ≤ b := by
  have ok : ∀ i ∈ L, ∀ x y z, gated H G R i x y z → H x y z := fun _ _ _ _ _ h => h.1
  apply activeBill lat pos ok
  exact bound _ (proj_active ok) (sp.weak le_rfl (by rintro _ _ _ _ ⟨x,h⟩;exact h.2.1))
    (by rintro _ _ _ _ ⟨x,h⟩;exact h.2.2)

theorem hit_damage {C b : ℝ} {G : I → Y → Z → Prop}
    (lat : Latin H) (pos : ∀ i ∈ L, 0 ≤ w i) (sp : FewNeighbors L V W G d n)
    (hd : 0 < d) (hC : 0 ≤ C) (small : C ≤ (d:ℝ)^2 * b)
    (hV : V.card ≤ n) (M : I → Y → Prop)
    (cost : ∀ y, mass L w (fun i => M i y) ≤ C) :
    bill L w U V W (gated H G fun i y _ => M i y) ≤ (n:ℝ)^2*b := by
  apply hit_bound lat pos sp
  intro T _ h sub
  exact scaled_damage hd small (bill_damage_left (O:=M) pos hV h sub hC cost)

theorem hit_damage' {C b : ℝ} {G : I → Y → Z → Prop}
    (lat : Latin H) (pos : ∀ i ∈ L, 0 ≤ w i) (sp : FewNeighbors L V W G d n)
    (hd : 0 < d) (hC : 0 ≤ C) (small : C ≤ (d:ℝ)^2 * b)
    (hW : W.card ≤ n) (M : I → Z → Prop)
    (cost : ∀ z, mass L w (fun i => M i z) ≤ C) :
    bill L w U V W (gated H G fun i _ z => M i z) ≤ (n:ℝ)^2*b := by
  apply hit_bound lat pos sp
  intro T _ h sub
  rw [total_swap]
  exact scaled_damage hd small (bill_damage_left (O:=M) pos hW h.rev
    (fun i hi z y u => sub i hi y z u) hC cost)

structure Menu (I X Y Z : Type*) where
  x : I → X → Prop
  y : I → Y → Prop
  z : I → Z → Prop
  qr : I → Y → Z → Prop
  rp : I → Z → X → Prop
  pq : I → X → Y → Prop
  speed : I → Y → Z → Prop
  star : Fin 4 → I → X → Y → Z → Prop

abbrev Menu.covers (m : Menu I X Y Z) (H : X → Y → Z → Prop) (g : Gates L U V W d n) :=
  fun i x y z => H x y z ∧ (
    g.qr i y z ∧ m.y i y ∨
    g.qr i y z ∧ m.z i z ∨
    g.pq i x y ∧ m.x i x ∨
    g.qr i y z ∧ m.qr i y z ∨
    g.rp i z x ∧ m.rp i z x ∨
    g.pq i x y ∧ m.pq i x y ∨
    g.qr i y z ∧ m.speed i y z ∨
    ∃ j, m.star j i x y z)

/-- Only C3 bounds are charged to the k-independent base budget B.
Actual H is the ground table for all three partners, including repetitions. -/
structure StarPrice (m : Menu I X Y Z) (L : Finset I) (w : I → ℝ)
    (J : Realization F H) (k : ℕ) (B : ℝ) : Prop where
  ok : ∀ j i, i ∈ L → ∀ x y z, m.star j i x y z → H x y z
  support : ∀ j x, mass L w (fun i => ∃ y z, m.star j i x y z) ≤ B
  cost : ∀ j x a b c, ¬D2.ordered J (x,a,b,c) →
    (k:ℝ) * mass L w (fun i =>
       m.star j i x a.1 a.2 ∧ m.star j i x b.1 b.2 ∧ m.star j i x c.1 c.2) ≤ B

/-- The positions and the velocities can use different specializations.
Combined jets at the second specialization need satisfy only first-order
equations and rank; the analytic star fee uses the raw jet direction. -/
structure Sheets (m : Menu I X Y Z) (s : Steps L w S B) (v : P → LocalOrder K)
    (J J' : Realization F H) (sl : RealSlice F) (ev : A →+* F)
    {A' : Subring K} (ev' : A' →+* F) where
  bx : ∀ x, mass L w (fun i => m.x i x) ≤ B
  by' : ∀ y, mass L w (fun i => m.y i y) ≤ B
  bz : ∀ z, mass L w (fun i => m.z i z) ≤ B
  qr : Sheet s v ev m.qr J.q J.r
  rp : Sheet s v ev m.rp J.r J.p
  pq : Sheet s v ev m.pq J.p J.q
  p : X → Jet F
  q : Y → Jet F
  r : Z → Jet F
  c : X → Y → Z → Jet F
  sp : Speeds J' sl p q r c
  axis : Bool
  left : Sheet s v ev' m.speed (pairV axis ∘ q) (pairV axis ∘ r)
  right : Sheet s v ev' m.speed (pairW axis ∘ q) (pairW axis ∘ r)

set_option maxHeartbeats 1200000 in
theorem sparse_union (D : Grid.Split sl) (big : Large F) {e : ℝ} (he : 0 < e) :
    ∃ k₀ : ℕ, ∀ {k : ℕ}, k₀ ≤ k →
      ∀ C : ℝ, 0 < C → ∃ d N : ℕ, 0 < d ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {J J' : Realization F H} {n : ℕ},
      N ≤ n → Table J sl n → Table J' sl n → D2.Off J →
      ∀ {K : Type} [Field K] {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {L : Finset I} {w : I → ℝ} {B : ℝ}
        {A A' : Subring K} {ev : A →+* F} {ev' : A' →+* F}
        {s : Steps L w S (C*B)}, 0 < B → productBound S v →
      ∀ (U : Finset X) (V : Finset Y) (W : Finset Z)
        (g : Gates L U V W d n) (m : Menu I X Y Z),
        StarPrice m L w J k B → Sheets m s v J J' sl ev ev' →
        ∀ E, (∀ i ∈ L, ∀ x y z, E i x y z → m.covers H g i x y z) →
        bill L w U V W E ≤ e * n^2 * B := by
  let δ := e/11
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨k₀,N₀,st⟩ := activeStars D big hδ
  refine ⟨k₀,?_⟩
  intro k hk C hC
  have h' : 0 < δ/C := by positivity
  obtain ⟨d₁,N₁,hd₁,g₁⟩ := pairContact D big h'
  obtain ⟨d₂,N₂,_,g₂⟩ := speedContact D big h'
  obtain ⟨d₃,h₃⟩ := exists_nat_gt (C/δ)
  let d := max (max d₁ d₂) d₃
  have le₁ : d₁ ≤ d := le_trans (le_max_left ..) (le_max_left ..)
  have le₂ : d₂ ≤ d := le_trans (le_max_right ..) (le_max_left ..)
  have hd : 0 < d := hd₁.trans_le le₁
  refine ⟨d,max N₀ (max N₁ N₂),hd,?_⟩
  intro X Y Z H J J' n hn T T' off K _ P I S v L w B A A' ev ev' s hB pr U V W g m pay b E ok
  have hCB : 0 < C*B := by positivity
  obtain ⟨h₀,h₁,h₂⟩ := (and_congr_right (fun _ => max_le_iff)).mp (max_le_iff.mp hn)
  have small : C*B ≤ (d:ℝ)^2*(δ*B) := by
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hB.le
    apply (div_le_iff₀ hδ).mp
    exact h₃.le.trans (by exact_mod_cast (le_max_right (max d₁ d₂) d₃).trans (Nat.le_self_pow (by decide : 2 ≠ 0) d))
  have a₁ := hit_damage (U:=U) T.lat s.pos g.capQ hd hCB.le small (labels_finset T.ys _) m.y b.by'
  have a₂ := hit_damage' (U:=U) T.lat s.pos g.capQ hd hCB.le small (labels_finset T.zs _) m.z b.bz
  have a₃ := hit_damage (U:=W) T.lat.rot.rot s.pos g.capP hd hCB.le small (labels_finset T.xs _) m.x b.bx
  rw [bill_turn] at a₃
  have a₄ : bill L w U V W (gated H g.qr m.qr) ≤ δ/C * n^2 * (C*B) := by
    apply hit_bound T.lat s.pos g.capQ
    intro R act sp sub
    exact g₁ h₁ T hCB pr V W R act (sp.weak le₁ fun _ _ _ _ => id) (b.qr.narrow sub)
  have a₅ : bill L w V W U (gated (rotH H) g.rp m.rp) ≤ δ/C * n^2 * (C*B) := by
    apply hit_bound T.lat.rot s.pos g.capR
    intro R act sp sub
    exact g₁ h₁ T.rot hCB pr W U R act (sp.weak le₁ fun _ _ _ _ => id) (b.rp.narrow sub)
  rw [bill_turn,bill_turn] at a₅
  have a₆ : bill L w W U V (gated (rotH (rotH H)) g.pq m.pq) ≤ δ/C * n^2 * (C*B) := by
    apply hit_bound T.lat.rot.rot s.pos g.capP
    intro R act sp sub
    exact g₁ h₁ T.rot.rot hCB pr U V R act (sp.weak le₁ fun _ _ _ _ => id) (b.pq.narrow sub)
  rw [bill_turn] at a₆
  have a₇ : bill L w U V W (gated H g.qr m.speed) ≤ δ/C * n^2 * (C*B) := by
    apply hit_bound T.lat s.pos g.capQ
    intro R act sp sub
    exact g₂ h₂ T' hCB pr V W R act (sp.weak le₂ fun _ _ _ _ => id)
      b.axis b.p b.q b.r b.c b.sp (b.left.narrow sub) (b.right.narrow sub)
  have a₈ : bill L w U V W (fun i x y z => ∃ j, m.star j i x y z) ≤ 4 * (δ*n^2*B) := by
    refine (bill_any s.pos m.star).trans ((sum_le_sum (s:=univ) (fun j _ =>
      st hk h₀ T off s.pos U V W (m.star j) (pay.ok j) hB.le
        (pay.support j) (pay.cost j))).trans_eq ?_)
    simp
  have join := bill_cap s.pos a₁ (bill_cap s.pos a₂ (bill_cap s.pos a₃
    (bill_cap s.pos a₄ (bill_cap s.pos a₅ (bill_cap s.pos a₆ (bill_cap s.pos a₇ a₈))))))
  refine (bill_mono s.pos ?_).trans (join.trans_eq ?_)
  · intro i hi x y z r
    obtain ⟨h,tr⟩ := ok i hi x y z r
    simp only [turn,gated,rotH]
    rcases tr with u|u|u|u|u|u|u|u
    · left; exact ⟨h,u⟩
    · right; left; exact ⟨h,u⟩
    · right; right; left; exact ⟨h,u⟩
    · right; right; right; left; exact ⟨h,u⟩
    · right; right; right; right; left; exact ⟨h,u⟩
    · right; right; right; right; right; left; exact ⟨h,u⟩
    · right; right; right; right; right; right; left; exact ⟨h,u⟩
    · right; right; right; right; right; right; right; exact u
  · dsimp [δ]
    field_simp
    ring

end
end Erdos104C4

#print axioms Erdos104C4.sparse_union
