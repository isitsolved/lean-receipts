import CapProductIX101

/- Positive capacity implies an actual simultaneously sub-isotropic
family, with explicit factor 2. No analytic barrier derivative. -/
namespace CapProjectionIX101
open Lean.Grind Classical CapVal101 CapWindowIX101 CapAD101
open CapWide101 (cnt cnt_zero cnt_succ cnt_add cnt_mul cnt_nonneg cnt_pos cnt_mono)
noncomputable section
set_option maxHeartbeats 2200000
variable {R β γ α : Type} [Field R] {V : List α} {t : List γ}
  {x y u h : γ → R} {S B : List (γ → R)} {k a w b : R} {n m p : Nat} {L : (γ → R) → γ → R} {H : List (γ → R)} {Y : α → List (γ → R)}


structure Action (t : List γ) (L : (γ → R) → γ → R) : Prop where
  lin : ∀ x y : γ → R, ∀ k : R, L (fun i => x i-k*y i) = (fun i => L x i-k*L y i)
  adj : ∀ u : γ → R, ∃ v : γ → R, ∀ x, dot t u (L x) = dot t v x

theorem id_action (t : List γ) : Action (R:=R) t id :=
  ⟨fun _ _ _ => rfl,fun u => ⟨u,fun _ => rfl⟩⟩

theorem Action.shrink (h : Action t L) (u : γ → R) :
    Action t (CapProjectionIX101.shrink t u ∘ L) := by
  constructor
  · intro x y k
    dsimp only [Function.comp]
    rw [h.lin,shrink_linear]
  · intro z
    obtain ⟨v,hv⟩ := h.adj (CapProjectionIX101.shrink t u z)
    refine ⟨v,?_⟩
    intro x
    dsimp only [Function.comp]
    rw [←hv]
    unfold CapProjectionIX101.shrink
    rw [dot_subR,dot_sub,dot_flip t u (L x)]
    grind

theorem Action.span (h : Action t L) (hx : InSpan t S x) :
    InSpan t (S.map L) (L x) := by
  intro u hu
  obtain ⟨v,hv⟩ := h.adj u
  rw [hv]
  exact hx v (fun y hy => (hv y).symm.trans (hu _ (List.mem_map.mpr ⟨_,hy,rfl⟩)))

def transformed (t : List γ) (Y : α → List (γ → R)) (L : (γ → R) → γ → R) (i : α) :=
  orthoRows t ((Y i).map L)

def top (t : List γ) (V : List α) (Y : α → List (γ → R))
    (L : (γ → R) → γ → R) (p : Nat) :=
  (fp V (fun i => vol t ((Y i).map L)))^p

def base (t : List γ) (V : List α) (H : List (γ → R)) (L : (γ → R) → γ → R) :=
  (vol t (H.map L))^V.length

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
open Lean.Grind.OrderedRing (mul_nonneg mul_pos mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right mul_lt_mul_of_pos_left mul_lt_mul_of_pos_right)

structure Legal (t : List γ) (V : List α) (H : List (γ → R)) (Y : α → List (γ → R))
    (L : (γ → R) → γ → R) : Prop where
  map : Action t L
  ambient : 0<vol t (H.map L)
  boxes : ∀ i ∈ V, 0<vol t ((Y i).map L)
  contract : ∀ x ∈ H, dot t (L x) (L x) ≤ 1

def Capacity (t : List γ) (V : List α) (H : List (γ → R)) (Y : α → List (γ → R)) (p : Nat) :=
  ∃ c : R, 0<c ∧ ∀ L, Legal t V H Y L → c*base t V H L ≤ top t V Y L p

theorem Legal.step (h : Legal t V H Y L) (root : CapRank101.PositiveRoots R) (hu : dot t u u=7) :
    Legal t V H Y (shrink t u ∘ L) := by
  refine ⟨h.map.shrink u,?_,?_,?_⟩
  · rw [←List.map_map]
    exact (shrink_positive root h.ambient hu).1
  · intro i hi
    rw [←List.map_map]
    exact (shrink_positive root (h.boxes i hi) hu).1
  intro x hx
  exact Std.le_trans (shrink_contract hu (L x)) (h.contract _ hx)

theorem violation_step (h : Legal t V H Y L) (root : CapRank101.PositiveRoots R)
    (hb : 16*b=1) (hn : 0<V.length)
    (fail : ¬Balanced t (V.flatMap (transformed t Y L)) V.length p) :
    ∃ L', Legal t V H Y L' ∧
      (1+b)*top t V Y L' p*base t V H L ≤ top t V Y L p * base t V H L' := by
  obtain ⟨u,hu,hg⟩ := normalized_witness root fail
  let L' := shrink t u ∘ L
  have h' : Legal t V H Y L' := h.step root hu
  refine ⟨L',h',?_⟩
  let f := fun i => projected t (transformed t Y L i) u
  have bound : ∀ i ∈ V, 0≤f i ∧ f i≤7 := by
    intro i hi
    refine ⟨fs_nonnegative (fun _ _ => sq_pos101 _),?_⟩
    exact Std.le_trans (projected_le root (h.boxes i hi) u) (by grind)
  have update : ∀ i ∈ V, 16*vol t ((Y i).map L') = (16-f i)*vol t ((Y i).map L) := by
    intro i hi
    unfold L'
    rw [←List.map_map]
    exact shrink_volume root (h.boxes i hi) hu
  have heavy : 14*cnt R V.length < cnt R p*fs V f := by
    unfold projected at hg
    rw [fsF] at hg
    exact hg
  have hnumer := volume_product hb bound h'.boxes update heavy
  have hdenom : 9*vol t (H.map L) ≤ 16*vol t (H.map L') := by
    unfold L'
    rw [←List.map_map]
    exact (shrink_positive root h.ambient hu).2
  exact compare_step hb hn hnumer hdenom
    (pow_nn (by have := fp_pos h'.boxes; grind) p) (vol_nonneg _ _)

theorem normalize (root : CapRank101.PositiveRoots R) (arch : ArchSize R)
    (init : Legal t V H Y id) (lower : Capacity t V H Y p) :
    ∃ L, Legal t V H Y L ∧ Balanced t (V.flatMap (transformed t Y L)) V.length p := by
  by_cases hn : 0<V.length
  · have hb : 16*((1:R)/16)=1 := by
      have hh : (1:R)/16*16=1 := Field.div_mul_cancel (by grind)
      grind
    apply descent (P:=fun L => top t V Y L p) (Q:=base t V H)
      arch (positive_scale hb) ⟨id,init⟩ _ lower
    · exact fun _ h fail => violation_step h root hb hn fail
    · exact fun _ h => pow_pos h.ambient _
  have empty : V=[] := List.length_eq_zero_iff.mp (by omega)
  refine ⟨id,init,?_⟩
  rw [empty,List.flatMap_nil,List.length_nil]
  intro x
  rw [fs_nil,cnt_zero]
  grind


variable {F ω ι : Type} [Field F] {v : ω → Place F} {d : Divisors v}
  {s : List F} {P : F → Prop} {b₀ : Basis d P s} {W : List (ι → F)} {A : α → ι → F}
  {c : Nat}

structure Coordinates (b₀ : Basis d P s) (A : α → ι → F) (V : List α) (W : List (ι → F))
    (c : Nat) (t : List γ) (H : List (γ → R)) (Y : α → List (γ → R)) : Prop where
  init : Legal t V H Y id
  factor : 0<c
  size : ∀ i ∈ V, (Y i).length=c*defect b₀ (A i) W
  rank : ∀ U : List α, U ⊆ V → ∀ D : List (ι → F), familyFill d P A U W D →
    ∃ B : List (γ → R), B.length ≤ c*D.length ∧ ∀ x ∈ U.flatMap Y, InSpan t B x

theorem Coordinates.place (h : Coordinates b₀ A V W c t H Y)
    (root : CapRank101.PositiveRoots R) (arch : ArchSize R) (lower : Capacity t V H Y p) :
    ∃ B : α → List (γ → R), Frame b₀ A V W p c t B := by
  obtain ⟨L,hL,bal⟩ := normalize root arch h.init lower
  refine ⟨transformed t Y L,h.factor,?_,?_,bal,?_⟩
  · intro i hi
    rw [transformed,ortho_length,List.length_map,h.size i hi]
  · exact fun i hi => ortho_ok root (hL.boxes i hi)
  intro U hs D hD
  obtain ⟨B,le,span⟩ := h.rank U hs D hD
  refine ⟨B.map L,by simpa using le,?_⟩
  intro x hx z hz
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hx
  apply ortho_in_span _ _ _ hm
  intro y hy
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
  exact hL.map.span (span w (List.mem_flatMap.mpr ⟨_,hi,hw⟩)) z hz

def PositiveCapacityModel (d : Divisors v) (α R : Type) [Field R] [LE R] [LT R] :=
  ∀ (ι : Type) (P : F → Prop) (s : List F) (b₀ : Basis d P s) (A : α → ι → F)
    (V : List α) (W : List (ι → F)) (p : Nat), Linear d P → V.Nodup →
    0 < p → Saturated b₀ A V W p →
      ∃ γ : Type, ∃ c : Nat, ∃ t : List γ, ∃ H : List (γ → R), ∃ Y : α → List (γ → R),
        Coordinates b₀ A V W c t H Y ∧ Capacity t V H Y p

theorem capacity_model (root : CapRank101.PositiveRoots R) (arch : ArchSize R)
    (h : PositiveCapacityModel d α R) : IsotropicModel d α R := by
  intro ι P s b₀ A V W p hp hn pp hs
  obtain ⟨γ,c,t,H,Y,coords,cap⟩ := h ι P s b₀ A V W p hp hn pp hs
  obtain ⟨B,hB⟩ := coords.place root arch cap
  exact ⟨γ,c,t,B,hB⟩

theorem capacity_basis {z : F} (res : ConstantResidue d) (hz : 0<sizeH d z)
    (root : CapRank101.PositiveRoots R) (arch : ArchSize R)
    (h : PositiveCapacityModel d α R) (J : Nat) :
    BasisIX d α J (2*chargeRate J) (anchorCost (2*chargeRate J) (2*windowRate J*sizeH d z)) :=
  model_basis res hz (capacity_model root arch h) J

end
end CapProjectionIX101
#print axioms CapProjectionIX101.normalize
#print axioms CapProjectionIX101.Coordinates.place
#print axioms CapProjectionIX101.capacity_basis
