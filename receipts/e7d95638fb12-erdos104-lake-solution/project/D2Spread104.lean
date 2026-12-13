import D2Range104

/-! Weighted rank estimates on the actual role. All principal costs are
over this exact enlarged window, not a newly chosen radius or measure. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster

open CapVal101
namespace Strip

variable {k h : ℕ} [DecidableEq α]
    {d : Erdos104.Anchor.Frame V A s U O k h γ}
    {S : Finset (Spot d.K)} {lo hi : Spot d.K → ℤ}
    (w : Erdos104.Anchor.Frame.Window d S lo hi)
    (cut : d.Site → Bool) (key : d.Site → Erdos104.Anchor.Frame.Name V)


variable {δ ε η B : ℝ}

omit [DecidableEq α] [Fintype Y] in
include w in
theorem unit_ord (e : Y→α) (inj : Function.Injective e) (mem : ∀ i,e i∈V)
    (o : Spot d.K) (ho : o∉S) {i j : Y} (ne : i≠j) :
    (meters d.K o).ord ((d.p (e i)).1 - (d.p (e j)).1) = 0 ∧
    (meters d.K o).ord ((d.p (e i)).2 - (d.p (e j)).2) = 0 := by
  have a := w.bill (mem i) (mem j)
  have t := d.separate (mem i) (mem j) (inj.ne ne)
  exact ⟨(ord_zero_iff _ t.1).mpr
    ((functionPrincipal d.K).outside t.1 o (fun q=>ho (a.1 q))),
    (ord_zero_iff _ t.2).mpr
    ((functionPrincipal d.K).outside t.2 o (fun q=>ho (a.2.1 q)))⟩

omit [DecidableEq α] [Fintype Y] in
theorem coordinates (e : Y→α) (inj : Function.Injective e) (mem : ∀ i,e i∈V) :
    separated (fun y => see d.v (d.p (e y))) := by
  constructor
  · intro i j eq
    by_contra n
    exact (d.separate (mem i) (mem j) (inj.ne n)).1
      (sub_eq_zero.mpr (d.v.injective eq))
  intro i j eq
  by_contra n
  exact (d.separate (mem i) (mem j) (inj.ne n)).2
    (sub_eq_zero.mpr (d.v.injective eq))

set_option maxHeartbeats 1500000 in
theorem widths (f : Limits γ δ ε η B) (hd : 0<δ) (n : f.n ≤ V.card)
    (W : span w cut ≤ B*d.S) (J : debt w cut key ≤ η*(V.card:ℝ)^2*d.S)
    (e : Y→α) (inj : Function.Injective e) (mem : ∀ i,e i∈V)
    (μ : Law Y) (small : ∀ i,μ.wt i≤(3/γ)/V.card)
    (clr : Erdos104D1.Clear univ (fun i=>see d.v (d.p (e i)))
      (Erdos104.Sampling.degree (Fin f.d)) f.r V.card) :
    let x := fun i=>(d.p (e i)).1
    let y := fun i=>(d.p (e i)).2
    (∀ p∈S, BddAbove (lengths μ (δ/2) (meters d.K p) x y)) ∧
    (∑ p∈S,width μ (δ/2) (meters d.K p) x y) ≤ ε*d.S*δ^2/5 := by
  intro x y
  let z : Y → Pt (⊤ : Subring d.K) :=
    fun i => (⟨x i,Subring.mem_top _⟩,⟨y i,Subring.mem_top _⟩)
  let Q := fun p => lengths μ (δ/2) (meters d.K p) x y
  have sep : separated (evalPts (ambient d.v) z) := coordinates (d:=d) e inj mem
  have thin : ∀ G,Plane (Erdos104.Sampling.degree (Fin f.d)) G → (∃ p,G p≠0) →
      AtMost (fun i=>G (evalPts (ambient d.v) z i)=0) (V.card/f.r) := by
    intro G deg nz
    apply fromCount
    rw [Nat.le_div_iff_mul_le f.pos,mul_comm]
    exact clr G deg nz
  have hh : 0 ≤ span w cut := sum_nonneg (fun _ _=>by unfold D3.bit;split <;> norm_num)
  have df : 0 < (f.d:ℝ) := by
    by_contra! eq
    linarith only [f.large,mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤δ/2) eq]
  have a : (0:ℝ)<(δ/2)^2*(f.d:ℝ)^3/256 := by positivity
  have z0 : ∀ p,0∈Q p := fun _ => .inl rfl
  have bound : ∀ t : Spot d.K → ℝ, (∀ p∈S,t p∈Q p) →
      ((δ/2)^2*(f.d:ℝ)^3/256)*(∑ p∈S,t p) ≤
        ((δ/2)^2*(f.d:ℝ)^3/256)*(ε*d.S*δ^2/5) := by
    intro t ht
    obtain ⟨ht',u,v,good⟩ := pick_lengths μ S (meters d.K) x y t ht
    have eq := weighted (D:=Fin f.d) (c:=1) (δ:=δ/2) μ small (ambient d.v) z sep thin
      (by simpa only [Fintype.card_fin] using f.samples V.card n)
      zero_le_one (by positivity)
      (by simpa only [Fintype.card_fin] using f.size)
      (by simpa only [Fintype.card_fin] using f.large)
      S (meters d.K) u v t ht' good
      (principal_formula (functionPlaces d.K) (functionPrincipal d.K) S)
      (fun p hp _ _ ne=>unit_ord w e inj mem p hp ne)
      hh (nn w cut key e) (row w cut key (Fin f.d) e inj mem)
    simp only [one_mul,Fintype.card_fin] at eq
    rw [div_mul_eq_mul_div]
    exact eq.trans (f.bounds V.card n _ _ _ d.pos W ((bill w cut key e inj mem).trans J))
  exact ⟨support_bounds S Q z0 a bound,
    le_of_mul_le_mul_left (sum_of_sup S Q z0 a bound) a⟩

end Strip
end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.Strip.widths
