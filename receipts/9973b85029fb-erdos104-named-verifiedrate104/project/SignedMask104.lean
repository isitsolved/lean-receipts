import SignedEdges104

/-! The desired final tolerance is fixed first. Initial J tolerance
depends on γ but not on the retained width; the grid dimension and N
are chosen only after the width. -/
namespace Erdos104.Anchor.G1
open Finset A0 A1 Erdos104Valuation
open Erdos104C4.Link (Seats)
open Erdos104C4.Bridge (Ready)
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

private theorem errors {B σ:ℝ} (p:0<B) (s:0<σ) :
    ∃ k N:ℕ, ∀ n:ℕ, N≤n → ∀ R S:ℝ, 0<S → R≤2*B*S →
      (n:ℝ)*(2*(k:ℝ)+3)^k*R ≤ σ*(n:ℝ)^2*S ∧
      (n:ℝ)^2*R/Real.sqrt ((k:ℝ)+1) ≤ σ*(n:ℝ)^2*S := by
  obtain ⟨k,hk⟩:=exists_nat_gt ((2*B/σ)^2)
  obtain ⟨N,hN⟩:=exists_nat_gt ((2*(k:ℝ)+3)^k*(2*B)/σ)
  refine ⟨k,N,?_⟩
  intro n big R S hS hR
  have a:2*B≤Real.sqrt ((k:ℝ)+1)*σ :=
    (div_le_iff₀ s).mp ((Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith only [hk]))
  have b:(2*(k:ℝ)+3)^k*(2*B)≤(n:ℝ)*σ :=
    (div_le_iff₀ s).mp (hN.le.trans (Nat.cast_le.mpr big))
  constructor
  · calc
      _ ≤ (n:ℝ)*(2*(k:ℝ)+3)^k*(2*B*S) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = ((2*(k:ℝ)+3)^k*(2*B))*((n:ℝ)*S) := by ring
      _ ≤ ((n:ℝ)*σ)*((n:ℝ)*S) := mul_le_mul_of_nonneg_right b (by positivity)
      _ = _ := by ring
  apply (div_le_iff₀ (by positivity : 0<Real.sqrt ((k:ℝ)+1))).mpr
  calc
    _ ≤ (n:ℝ)^2*(2*B*S) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ ≤ (n:ℝ)^2*((Real.sqrt ((k:ℝ)+1)*σ)*S) := by gcongr
    _ = _ := by ring

structure Mask (sl:RealSlice ℂ) (γ:ℝ) (τ:ℕ→ℕ) (η:ℝ) where
  task : Erdos104C4.Bridge.Task
  width : ℝ
  positive : 0<width
  read : ∀ {α E X Y Z:Type} [DecidableEq α] [Fintype X] [Fintype Y] [Fintype Z]
    {V:Finset α} {A:Finset E} {s:E→Finset α} {H:X→Y→Z→Prop} {l:Seats V A s H}
    {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {M:Finset ℕ} {g p:ℕ}
    (b:Panel sl P C l γ τ M g p) (_ : Roster l),
    Design A s V γ → M1.sharp s A P → Ready task M g p V.card →
    ∀ {T:Finset (Spot b.base.K)} {lo hi:Spot b.base.K→ℤ}, Frame.Window b.base T lo hi →
    ∃ (cut:b.base.Site→Bool) (key:b.base.Site→Frame.Name V),
      (∑ t∈cells T lo hi,keep cut t) ≤ width*b.base.S ∧
      debt b.base (cells T lo hi) cut key ≤ η*(V.card:ℝ)^2*b.base.S

theorem mask {sl:RealSlice ℂ} {γ η:ℝ}
    (S:Grid.Split sl) (big:Large ℂ) (conj:∀z,sl.star z=Star.star z)
    (pg:0<γ) (τ:ℕ→ℕ) (pe:0<η) :
    Nonempty (Mask sl γ τ η) := by
  let C₀:=max (1/γ) (16/γ^2)
  have hC:0<C₀:=by unfold C₀;positivity
  let σ:=η/(4*C₀+1)
  have hσ:0<σ:=by unfold σ;positivity
  obtain ⟨f⟩:=input S big conj pg τ (show 0<σ/6 by positivity)
  obtain ⟨k,N,pay⟩:=errors f.positive hσ
  let task:Erdos104C4.Bridge.Task := {f.task with n:=max f.task.n N}
  refine ⟨⟨task,f.width,f.positive,?_⟩⟩
  intro α E X Y Z _ _ _ _ V A s H l P C M g p b r D sh ready T lo hi w
  have u:Ready f.task M g p V.card:=
    ⟨ready.1,ready.2.1,ready.2.2.1,(le_max_left _ _).trans ready.2.2.2⟩
  have n:N≤V.card:=(le_max_right _ _).trans ready.2.2.2
  obtain ⟨cut,key,hW,hJ⟩:=f.read b r D sh u w
  let R:=2*∑t∈cells T lo hi,keep cut t
  have hR:R≤2*f.width*b.base.S:=by unfold R;linarith only [hW]
  obtain ⟨x,y⟩:=pay V.card n R b.base.S b.base.pos hR
  have a:=gram r D w b.small cut key k
  refine ⟨cut,key,hW,a.trans ?_⟩
  have q:(4*C₀+1)*σ=η := mul_div_cancel₀ _ (by positivity : 4*C₀+1≠0)
  calc
    _ ≤ C₀*(6*(σ/6*(V.card:ℝ)^2*b.base.S)+σ*(V.card:ℝ)^2*b.base.S+
          2*(σ*(V.card:ℝ)^2*b.base.S))+σ*(V.card:ℝ)^2*b.base.S :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hJ (by norm_num)) x)
        (mul_le_mul_of_nonneg_left y (by norm_num))) hC.le) y
    _ = ((4*C₀+1)*σ)*(V.card:ℝ)^2*b.base.S := by ring
    _ = _ := by rw [q]

end
end Erdos104.Anchor.G1
#print axioms Erdos104.Anchor.G1.mask