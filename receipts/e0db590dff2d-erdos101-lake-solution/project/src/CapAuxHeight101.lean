import CapAuxRows101

namespace CapAuxHeight101
open CapChart101 CapVal101 CapAD101 CapAuxRows101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {V F K ω:Type} [Field F] [Field K] (W:Bundle V F K)
  {a b c:V} {e f:Quad V} {H D J C:ℕ} {v:ω→Place K} (d:Divisors v)

theorem row_at (u:Place K) (a:V) (i:XYZ) :
    At u (row W a i) (-((debt u (W.x a):ℤ)+debt u (W.y a))) := by
  unfold row
  split
  · split
    · exact (At.one u).lower (by omega)
    exact (debt_at u (W.x a)).lower (by omega)
  split
  · exact (debt_at u (W.y a)).lower (by omega)
  split
  · exact At.zero _ _
  exact (At.one u).lower (by omega)

theorem row_height (ha:a∈W.ids) :
    pointHeight d W.ids (row W) a ≤ sizeH d (W.x a)+sizeH d (W.y a) := by
  let P:=chosen d W.ids (row W)
  let dx:=fun w=>debt (v w) (W.x a)
  let dy:=fun w=>debt (v w) (W.y a)
  have hz : 0≤ zsum P (fun w=>floorOrd (row W) v w a+((dx w:ℤ)+dy w)) := by
    rw [← zsum_zero P]
    apply zsum_mono
    intro w _
    obtain ⟨i,hi,he⟩:=(coordinate_min (points W) ha v w).1
    have hc : -((dx w:ℤ)+dy w)≤floorOrd (row W) v w a:=by
      rw [←he]
      exact (row_at W (v w) a i).resolve_left hi
    omega
  rw [zsum_add,zsum_add,←mass_cast,←mass_cast] at hz
  have hx:mass P dx≤sizeH d (W.x a):= debt_le d (chosen_support d W.ids (row W)).1 _
  have hy:mass P dy≤sizeH d (W.y a):= debt_le d (chosen_support d W.ids (row W)).1 _
  change (-zsum P (fun w=>floorOrd (row W) v w a)).toNat ≤ _
  omega
theorem restore :
    mass W.marks (fun e=>sizeH d (W.ratio e)) =
    mass (works W) (fun e=>height (chosen d W.ids (row W)) v (W.ratio (back W e))) := by
  rw [works,mass_map]
  apply mass_congr
  intro e he
  rw [inverse W he]
  have edge:=true_ratio W (List.mem_map_of_mem he)
  rw [inverse W he] at edge
  have hr:W.ratio e≠0:=by
    obtain ⟨ia,_,ic,_⟩:=vertices W he
    have hne:(fix W e).c≠(fix W e).a:=Ne.symm (W.order _ he).1.2.1
    obtain ⟨i,j,hz⟩:=(points W).distinct _ ic _ ia hne
    rw [gain_minor edge.relation] at hz
    exact left_ne_zero_of_mul hz
  rw [sizeH_nz d hr,ratio_full d (points W) (properE W he) (vertices W he) edge]
def Sparse (W:Bundle V F K) (D:ℕ) :=
  ∀ j:Atom W.ids (row W) plane D,
    pop (works W) (doubleZero (zeros (row W) j.1)) ≤ W.ids.length^2 / D^5

variable {R:Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

theorem threshold (hr : CapRank101.PositiveRoots R) (ha : CapWide101.Accumulates R)
    (J C D:ℕ) (hD:2≤D) (ht:336*J*(2*C)≤D) :
    ∃N:ℕ,∀{V F K ω:Type} [Field F] [Field K] [Lean.Grind.IsCharP K 0]
      (W:Bundle V F K) {v:ω→Place K} (d:Divisors v), W.ids.length^2≤J*W.marks.length →
      N≤W.ids.length → Sparse W D → ∀ H:ℕ,
      (∀a∈W.ids,sizeH d (W.x a)≤H ∧ sizeH d (W.y a)≤H) →
      C*mass W.marks (fun e=>sizeH d (W.ratio e)) ≤ H*W.marks.length := by
  obtain ⟨m,_,sup⟩:=CapProject101.support hr ha (Nat.pow_pos (by omega : 0<D) : 0<D^21)
  refine ⟨m+D^10,?_⟩
  intro V F K ω _ _ _ W v d den large sparse H low
  have up:∀a∈W.ids,pointHeight d W.ids (row W) a≤2*H := by
    intro a ha
    apply le_trans (row_height W d ha)
    obtain ⟨h₁,h₂⟩:=low _ ha
    omega
  obtain ⟨p⟩:=chosen_points d (points W) up
  have ok:DispersionInput W.ids (row W) (works W) (chosen d W.ids (row W))
      (distance (row W) v) .complementary J D:=by
    refine ⟨hD,by omega,W.real.nv,nodup W,fun e he=>(legal W he).1,fun e he=>(legal W he).2,
      unique W,by rwa [marks],sparse,?_⟩
    exact sup p (by omega) W.real.nv (nodup W) (fun _ he=>(legal W he).1)
      (fun _ he=>(legal W he).2) (unique W) (col W) (nonflat W)
      (fun w _=>divisor_residue_zero d w)
  have a:=affine_gain p ok (fun e=>W.ratio (back W e)) (fun _ he=>true_ratio W he) (2*C) ht
  rw [marks,←restore,Nat.mul_assoc,show W.marks.length*(2*H)=2*(H*W.marks.length) by ring] at a
  exact Nat.le_of_mul_le_mul_left a (by decide)
end
end CapAuxHeight101
#print axioms CapAuxHeight101.row_height
#print axioms CapAuxHeight101.restore
#print axioms CapAuxHeight101.threshold
