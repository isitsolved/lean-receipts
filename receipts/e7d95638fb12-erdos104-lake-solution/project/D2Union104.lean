import D2Cover104

/-! D2. The eleven payments in the sparse near-diameter estimate, with
the two independent role rotations explicitly transported. -/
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


open UnitCircleNetwork.T4.QE.Packets
variable {U : Finset X} {a e β : ℝ} {r : ℕ}
    {E : I → X → Y → Z → Prop}

def Echo (L : Finset I) (w : I → ℝ) (H : X → Y → Z → Prop)
    (V : Finset Y) (W : Finset Z) (R : I → Y → Z → Prop)
    (r n : ℕ) (B : ℝ) :=
  ∀ T : I → Y → Z → Prop, active L H T → FewNeighbors L V W T r n →
    (∀ i∈L, ∀ y z, T i y z → R i y z) → total L w V W T ≤ B

def Tracked (s : Steps L w S 0) (v : P → LocalOrder K) (f : Local.Fieldwork k H K)
    (E : I → X → Y → Z → Prop) :=
  ∀ i∈L, ∀ x y z, E i x y z → H x y z ∧
    high (stage s v i) (2*s.h i) (Triad.disc (f.q y).pos (f.r z).pos - 4)

set_option maxHeartbeats 1300000 in
theorem settle (s : Steps L w S 0) (pr : productBound S v)
    (hp : ∀ i∈L, 0<s.h i) (T : Table J sl n) (o : D2.Off J) (g : Local.Base ev f J)
    (rates : Local.Rates f S v D (C*D)) (hd : 0≤D) (hc : 0≤C)
    (ta : 8*a ≤ δ*n) (deg : ∀ x, δ*n ≤ (edges H x V W).card)
    (hk : 1<k) (ha : 0<a) (hr : 0<r) (le : 4*(r:ℝ)^2*a ≤ n)
    (he : 0<e) (hm : 4 ≤ (m:ℝ)*e) (ad : allowance k C ≤ (r:ℝ)^2*e)
    (co : bill L w U V W (fun i x y z => E i x y z ∧ coarse s v f U V W a i)
      ≤ e*n^2*D)
    (pq : Echo L w (rotH (rotH H)) U V (meets s v f.p f.q) r n (e*n^2*D))
    (rp : Echo L w (rotH H) W U (meets s v f.r f.p) r n (e*n^2*D))
    (qr : Echo L w H V W (still s v f) r n (e*n^2*D))
    (st : bill L w U V W (fun i x y z => ∃ j, Fly s v f V W δ n m j i x y z)
      ≤ 4*(e*n^2*D))
    (tracked : Tracked s v f E) :
    bill L w U V W E ≤ 11*e*n^2*D := by
  let B := coarse s v f U V W a
  let G := core s v f U V W a
  have cap := bounded s v f U V W hk ha.le le
  have upper := highCost (U:=U) (V:=V) (W:=W) s pr T o g rates hd he hm
  have size : allowance k C*D ≤ (r:ℝ)^2*(e*D) := by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ad hd
  have pay : 0≤allowance k C*D := by unfold allowance;positivity
  have left := hit_damage (U:=U) T.lat s.pos cap hr pay size (labels_finset T.ys _)
    (fun i y => ¬cold s v k i (f.q y)) (damage s f.q rates.mid)
  have right := hit_damage' (U:=U) T.lat s.pos cap hr pay size (labels_finset T.zs _)
    (fun i z => ¬cold s v k i (f.r z)) (damage s f.r rates.right)
  have cP : ∀ i, crowd s v (fun x => (f.p x).pos) U a i → B i :=
    fun _ h => .inr (.inr (.inr (.inr (.inl h))))
  have cQ : ∀ i, crowd s v (fun y => (f.q y).pos) V a i → B i :=
    fun _ h => .inr (.inr (.inr (.inr (.inr (.inl h)))))
  have cR : ∀ i, crowd s v (fun z => (f.r z).pos) W a i → B i :=
    fun _ h => .inr (.inr (.inr (.inr (.inr (.inr h)))))
  have upq : bill L w W U V
      (gated (rotH (rotH H)) (pairGate s v f.p f.q B) (meets s v f.p f.q)) ≤ e*n^2*D :=
    hit_bound T.lat.rot.rot s.pos (narrow s v _ _ _ _ ha le cP cQ) pq
  have urp : bill L w V W U
      (gated (rotH H) (pairGate s v f.r f.p B) (meets s v f.r f.p)) ≤ e*n^2*D :=
    hit_bound T.lat.rot s.pos (narrow s v _ _ _ _ ha le cR cP) rp
  have uqr : bill L w U V W (gated H G (still s v f)) ≤ e*n^2*D :=
    hit_bound T.lat s.pos cap qr
  rw [bill_turn] at upq
  rw [bill_turn,bill_turn] at urp
  have union := bill_cap s.pos co (bill_cap s.pos upper (bill_cap s.pos left
    (bill_cap s.pos right (bill_cap s.pos upq (bill_cap s.pos urp
    (bill_cap s.pos uqr st))))))
  refine (bill_mono s.pos ?_).trans (union.trans_eq ?_)
  · intro i hi x y z h
    obtain ⟨t,lo⟩ := tracked _ hi _ _ _ h
    by_cases b : B i
    · exact .inl ⟨h,b⟩
    right
    by_cases u : close4 s v f m i x y z
    · exact .inl u
    right
    have p : G i y z := ⟨b,lo⟩
    by_cases q : cold s v k i (f.q y)
    · right
      by_cases d : cold s v k i (f.r z)
      · right
        by_cases g₁ : meets s v f.p f.q i x y
        · exact .inl ⟨t,⟨b,g₁⟩,g₁⟩
        right
        by_cases g₂ : meets s v f.r f.p i z x
        · exact .inl ⟨t,⟨b,g₂⟩,g₂⟩
        right
        by_cases g₃ : still s v f i y z
        · exact .inl ⟨t,p,g₃⟩
        exact .inr (splitCase T (hp _ hi) ta deg x y z t lo b u q d g₁ g₂ g₃)
      exact .inl ⟨t,p,d⟩
    exact .inl ⟨t,p,q⟩
  ring

end
end Erdos104C4.FourEdge
