import A1Packet104
import CapRealSpanIX101
import CapCompleteIX101
import A1Square104

/-! Low-height group pricing. -/

namespace Erdos104.Frames
open Finset Module CapProjectionIX101 CapWide101 CapVal101
open scoped Classical
noncomputable section
variable {γ α : Type} [Fintype γ]

theorem completeReal : CapOrder101.Complete ℝ := by
  intro P h k
  exact ⟨sSup {x | P x},fun _ g => le_csSup k g,fun _ y => csSup_le h y⟩

theorem root : CapRank101.PositiveRoots ℝ := complete_roots completeReal

theorem count (n:ℕ) : cnt ℝ n = n := by
  induction n with
  | zero => rw [cnt_zero,Nat.cast_zero]
  | succ n ih => rw [cnt_succ,ih,Nat.cast_succ]

def hull (S : List (γ→ℝ)) := Submodule.span ℝ {x | x∈S}
def axesList (γ:Type) [Fintype γ] : List γ := univ.toList

variable {S : List (γ→ℝ)} {x : γ→ℝ}

theorem hull_iff : x ∈ hull S ↔ InSpan (axesList γ) S x := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · intro f hf
    have u : x∈Submodule.span ℝ {z | z∈S} := h
    refine Submodule.span_induction (p:=fun y _ => dot (axesList γ) f y=0)
      (fun z hz => hf z hz) ?_ ?_ ?_ u
    · exact InSpan.zero _ S f hf
    · intro a b _ _ ha hb
      have e : a+b = fun i => a i - (-1:ℝ)*b i := by ext;simp
      rw [e,dot_subR,ha,hb,mul_zero,sub_zero]
    · intro c a _ ha
      have e : c • a = fun i => (0:ℝ)-(-c)*a i := by ext;simp
      rw [e,dot_subR,ha,mul_zero,sub_zero]
      exact InSpan.zero _ S f hf
  refine h.induct (P:=fun z => z∈hull S) ?_ ?_ ?_ (nodup_toList _)
  · intro z hz
    rw [show z=0 by funext i; exact hz i (by simp [axesList])]
    exact (hull S).zero_mem
  · intro a b h g r
    exact (hull S).sub_mem h ((hull S).smul_mem r g)
  · exact fun z hz => Submodule.subset_span (show z ∈ {x | x∈S} from hz)

theorem hull_rank (h : 0 < vol (axesList γ) S) : finrank ℝ (hull S) = S.length := by
  induction S with
  | nil =>
    unfold hull
    rw [show {x : γ → ℝ | x ∈ []} = ∅ by ext; simp,Submodule.span_empty,finrank_bot,List.length_nil]
  | cons x l ih =>
    obtain ⟨v,i⟩ := vol_cons_iff.mp h
    have nx : x ∉ hull l := fun e => i (hull_iff.mp e)
    have nz : x ≠ 0 := fun e => nx (e.symm ▸ (hull l).zero_mem)
    have d : Disjoint (hull l) (Submodule.span ℝ {x}) :=
      Submodule.disjoint_span_singleton.mpr (fun e => (nx e).elim)
    have eq : hull (x::l) = hull l ⊔ Submodule.span ℝ {x} := by
      unfold hull
      rw [show {z | z∈x::l} = insert x {z | z∈l} by ext; simp, Submodule.span_insert,sup_comm]
    have t := Submodule.finrank_sup_add_finrank_inf_eq (hull l) (Submodule.span ℝ {x})
    rw [d.eq_bot,finrank_bot,add_zero,finrank_span_singleton nz,ih v,←eq] at t
    exact t

theorem listOf (W : Submodule ℝ (γ→ℝ)) :
    ∃ S, hull S = W ∧ 0<vol (axesList γ) S ∧ S.length=finrank ℝ W := by
  let b := finBasis ℝ W
  let S := List.ofFn fun i => (b i).val
  obtain ⟨B,l,v,h⟩ := real_basis (axesList γ) S
  have eq : hull B = W := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (l.subset hx)
      exact (b i).property
    intro x hx
    let w : W := ⟨x,hx⟩
    have q := congrArg W.subtype (b.sum_repr w)
    change _ = x at q
    rw [←q,map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [map_smul]
    exact (hull B).smul_mem _ (hull_iff.mpr (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  exact ⟨B,eq,v,(hull_rank v).symm.trans (by rw [eq])⟩

end
end Erdos104.Frames


namespace Erdos104.Frames
open Finset Module CapProjectionIX101 CapWide101 CapVal101
open scoped Classical
noncomputable section
variable {γ α : Type} [Fintype γ]

variable {S : List (γ→ℝ)} {V : Finset α}

theorem flat_eq {β : Type} [AddCommMonoid β] (s : Finset α) (f : α→β) :
    (s.toList.map f).sum = ∑ i∈s,f i := by
  rw [←List.sum_toFinset f (nodup_toList _), toList_toFinset]

theorem scalar_eq (s : Finset α) (f : α→ℝ) :
    fs s.toList f = ∑ i∈s,f i := flat_eq s f

omit [Fintype γ] in
theorem span_of {x : γ→ℝ} (h : x∈S) : x ∈ hull S :=
  Submodule.subset_span (show x∈{y | y∈S} from h)

def total {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (V : Finset α) (W : α → Submodule K E) := ⨆ i∈V, W i

theorem into_total {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (W : α → Submodule K E) {i : α} (h : i∈V) : W i ≤ total V W :=
  le_iSup₂_of_le i h le_rfl

def Stable {E : Type} [AddCommGroup E] [Module ℝ E]
    (V : Finset α) (W : α → Submodule ℝ E) (p : ℕ) :=
  ∀ T : Submodule ℝ E, p * ∑ i∈V,finrank ℝ ↥(W i ⊓ T) ≤ V.card * finrank ℝ T

variable {p : ℕ} {W : α → Submodule ℝ (γ → ℝ)}

theorem flags {Y : α → List (γ → ℝ)}
    (gen : ∀ i,hull (Y i) = W i) (m : Stable V W p) :
    FlagSparse (axesList γ) V.toList Y p := by
  intro J perm F tri l r split U g
  let T := hull (V.toList.flatMap U)
  obtain ⟨B,eq,b,rb⟩ := listOf T
  have ub : finrank ℝ T ≤ r.length := by
    rw [←rb]
    apply flag_span_bound root (nodup_toList _) perm tri split b
    intro x hx j hj
    have ht : x ∈ T := eq ▸ span_of hx
    apply hull_iff.mp ht
    intro z hz
    obtain ⟨i,hi,k⟩ := List.mem_flatMap.mp hz
    exact (g i hi).2 z k |>.2 j hj
  have bound (i) (hi : i∈V) : (U i).length ≤ finrank ℝ ↥(W i ⊓ T) := by
    have u := g i (mem_toList.mpr hi)
    rw [←hull_rank u.1]
    apply Submodule.finrank_mono
    refine Submodule.span_le.mpr ?_
    intro x hx
    refine ⟨?_,span_of (List.mem_flatMap.mpr ⟨i,mem_toList.mpr hi,hx⟩)⟩
    rw [←gen]
    exact hull_iff.mpr (u.2 x hx).1
  rw [CapAD101.mass,flat_eq,length_toList]
  exact (Nat.mul_le_mul_left _ (sum_le_sum bound)).trans
    ((m T).trans (Nat.mul_le_mul_left _ ub))

end
end Erdos104.Frames


namespace Erdos104.Frames
open Finset Module CapProjectionIX101 CapWide101 CapVal101
open scoped Classical
noncomputable section
variable {γ α : Type} [Fintype γ]

variable {V : Finset α} {p : ℕ} {W : α → Submodule ℝ (γ → ℝ)}

structure Ledger (V : Finset α) (p : ℕ) (d : α → ℕ) (r : Finset α → ℕ)
    (b : α → α → ℝ) : Prop where
  nn : ∀ i j,0 ≤ b i j
  diag : ∀ i∈V,b i i = d i
  bound : (p:ℝ) * (∑ i∈V,∑ j∈V,b i j) ≤ 2*V.card*∑ i∈V,(d i:ℝ)
  localBound : ∀ S⊆V,2*(∑ i∈S,(d i:ℝ)) ≤ r S + (∑ i∈S,∑ j∈S,b i j)

omit [Fintype γ] in
theorem pair_fs (B : α → List (γ → ℝ)) (V : Finset α) (t : List γ) :
    cross t (V.toList.flatMap B) (V.toList.flatMap B) =
    ∑ i∈V,∑ j∈V,cross t (B i) (B j) := by
  rw [cross_pairs,CapWindowIX101.orderedPairs,fsF,scalar_eq]
  apply sum_congr rfl
  intro i _
  rw [fsM,scalar_eq]

theorem place (h : Stable V W p) (hp : 0<p) :
    ∃ b, Ledger V p (fun i => finrank ℝ (W i)) (fun s => finrank ℝ (total s W)) b := by
  choose Y gen vol size using fun i => listOf (W i)
  let t := axesList γ
  obtain ⟨L,k,q⟩ := flag_normalize (complete_accumulates completeReal) completeReal root
    (show t.Nodup from nodup_toList _) (fun i _ => vol i) (flags gen h) hp
  let B := transformed t Y L
  let g := fun i j => cross t (B i) (B j)
  have ort (i) (hi : i∈V) : Ortho t (B i) := ortho_ok root (k.boxes i (mem_toList.mpr hi))
  have eq (i) : (B i).length=finrank ℝ (W i) := by
    rw [show B i = orthoRows t ((Y i).map L) from rfl,ortho_length,List.length_map,size]
  have a (S:Finset α) (hs:S⊆V) :
      trace t (S.toList.flatMap B) = ∑ i∈S,(finrank ℝ (W i):ℝ) := by
    rw [flat_trace,scalar_eq]
    apply sum_congr rfl
    intro i hi
    rw [(ort i (hs hi)).trace_eq,count,eq]
  refine ⟨g,fun _ _ => cross_nonneg _ _ _,?_,?_,?_⟩
  · intro i hi
    change cross t (B i) (B i) = _
    rw [(ort i hi).own,count,eq]
  · have u : cnt ℝ p * cross t (V.toList.flatMap B) (V.toList.flatMap B) ≤
        2*cnt ℝ V.toList.length*trace t (V.toList.flatMap B) := q.total
    rw [pair_fs,a V (Subset.refl V),count,count,length_toList] at u
    exact u
  intro S hs
  obtain ⟨A,e,_,m⟩ := listOf (total S W)
  have rank : ∀ x∈S.toList.flatMap B, InSpan t (A.map L) x := by
    intro x hx f hf
    obtain ⟨i,hi,u⟩ := List.mem_flatMap.mp hx
    apply ortho_in_span t ((Y i).map L) _ u
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    have w : z ∈ hull A := by
      rw [e]
      exact into_total W (mem_toList.mp hi) (by rw [←gen];exact span_of hz)
    exact k.map.span (hull_iff.mp w) f hf
  have r := low_rank rank
  rw [pair_fs,a S hs,count,List.length_map,m] at r
  exact r

end
end Erdos104.Frames


namespace Erdos104.Frames
open Finset Module CapProjectionIX101 CapWide101 CapVal101
open scoped Classical
noncomputable section
variable {γ α : Type} [Fintype γ]

variable {E β : Type} [AddCommGroup E] {V : Finset α} {p : ℕ}

def Apart {K : Type} [Field K] [Module K E] (S : Finset α) (W : α → Submodule K E) :=
  ∀ x:S → E, (∀ i,x i ∈ W i.val) → ∑ i,x i=0 → ∀ i,x i=0

variable [Module ℝ E] [FiniteDimensional ℝ E]

theorem charge {W : α → Submodule ℝ E} (a : Apart V W) (T : Submodule ℝ E) :
    ∑ i∈V,finrank ℝ ↥(W i ⊓ T) ≤ finrank ℝ T := by
  let P (i:V) := W i.val ⊓ T
  let G : ((i:V) → P i) →ₗ[ℝ] T :=
    ∑ i:V,(Submodule.inclusion (show P i ≤ T from inf_le_right)).comp (LinearMap.proj i)
  have inj : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have q : ∑ i:V,(z i).val = 0 := by
      unfold G at hz
      rw [LinearMap.sum_apply] at hz
      have e := congrArg T.subtype hz
      rw [map_sum,map_zero] at e
      exact e
    have g := a (fun i => (z i).val) (fun i => (z i).property.1) q
    exact funext fun i => Subtype.ext (g i)
  have j := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi_fintype ℝ (M:=fun i : V => ↥(P i))] at j
  rw [← Finset.sum_attach]
  exact j

theorem stable {W : α → Submodule ℝ E} [Fintype β]
    (f : α → β) (groups : ∀ j,Apart (V.filter fun i => f i=j) W)
    (many : p*Fintype.card β ≤ V.card) : Stable V W p := by
  intro T
  rw [← V.sum_fiberwise f]
  have q := sum_le_sum (s:=univ) (fun j _ => charge (groups j) T)
  rw [sum_const,card_univ,smul_eq_mul] at q
  refine (Nat.mul_le_mul_left p q).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ many

omit [FiniteDimensional ℝ E] in
theorem apart_map {E' : Type} [AddCommGroup E'] [Module ℝ E']
    {W : α → Submodule ℝ E} (a : Apart V W) (f : E →ₗ[ℝ] E') (inj : Function.Injective f) :
    Apart V (fun i => (W i).map f) := by
  intro x mem eq
  choose y u r using (show ∀ i:V, ∃ z∈W i.val, f z=x i from mem)
  have z : ∑ i,y i=0 := by
    apply inj
    rw [map_sum,map_zero]
    simpa only [r] using eq
  exact fun i => (r i).symm.trans (by rw [a y u z i,map_zero])

theorem real_ledger {W : α → Submodule ℝ E} [Fintype β] (f : α → β)
    (groups : ∀ j,Apart (V.filter fun i => f i=j) W)
    (many : p*Fintype.card β ≤ V.card) (hp : 0<p) :
    ∃ b, Ledger V p (fun i => finrank ℝ (W i)) (fun s => finrank ℝ (total s W)) b := by
  let u := (finBasis ℝ E).equivFun
  let Z := fun i => (W i).map u.toLinearMap
  have v (j) : Apart (V.filter fun i => f i=j) Z := apart_map (groups j) _ u.injective
  have r (T:Submodule ℝ E) : finrank ℝ (T.map u.toLinearMap) = finrank ℝ T :=
    (Submodule.equivMapOfInjective _ u.injective T).finrank_eq.symm
  have a : (fun i => finrank ℝ (W i)) = fun i => finrank ℝ (Z i) :=
    funext fun i => (r _).symm
  have d : (fun s => finrank ℝ (total s W)) = fun s => finrank ℝ (total s Z) := by
    funext s
    have w : (total s W).map u.toLinearMap = total s Z := by
      unfold total
      rw [Submodule.map_iSup]
      apply congrArg iSup
      funext i
      rw [Submodule.map_iSup]
    rw [←r (total s W),w]
  rw [a,d]
  exact place (stable f v many) hp

end
end Erdos104.Frames


namespace Erdos104.Frames
open Finset Module CapProjectionIX101 CapWide101 CapVal101
open scoped Classical
noncomputable section
variable {γ α : Type} [Fintype γ]

variable {E β : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  {V : Finset α} {p : ℕ} {W : α → Submodule ℂ E}

theorem Ledger.half {d : α → ℕ} {r : Finset α → ℕ} {b : α → α → ℝ}
    (h : Ledger V p (fun i => 2*d i) (fun S => 2*r S) b) :
    Ledger V p d r (fun i j => b i j / 2) := by
  refine ⟨fun i j => div_nonneg (h.nn i j) (by norm_num),?_,?_,?_⟩
  · intro i hi
    rw [h.diag i hi]
    push_cast
    ring
  · have g := h.bound
    push_cast at g
    rw [←mul_sum] at g
    simp only [← sum_div]
    linarith only [g]
  intro S hs
  have m := h.localBound S hs
  push_cast at m
  rw [←mul_sum] at m
  simp only [←sum_div]
  linarith only [m]

theorem complex_ledger [Fintype β] (f : α → β)
    (groups : ∀ j,Apart (V.filter fun i => f i=j) W)
    (many : p*Fintype.card β ≤ V.card) (hp : 0<p) :
    ∃ b, Ledger V p (fun i => finrank ℂ (W i)) (fun s => finrank ℂ (total s W)) b := by
  let : Module ℝ E := Module.compHom E (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ E := IsScalarTower.of_compHom _ _ _
  let : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let Z := fun i => (W i).restrictScalars ℝ
  have g (j) : Apart (V.filter fun i => f i=j) Z := groups j
  obtain ⟨b,h⟩ := real_ledger f g many hp
  have r (T:Submodule ℂ E) : finrank ℝ (T.restrictScalars ℝ) = 2 * finrank ℂ T := by
    rw [←Complex.finrank_real_complex]
    exact (Module.finrank_mul_finrank ℝ ℂ T).symm
  have a : (fun i => finrank ℝ (Z i)) = fun i => 2*finrank ℂ (W i) :=
    funext fun i => r (W i)
  have d : (fun s => finrank ℝ (total s Z)) = fun s => 2*finrank ℂ (total s W) := by
    funext s
    have w : (total s W).restrictScalars ℝ = total s Z := by
      unfold total
      rw [Submodule.restrictScalars_iSup]
      apply congrArg iSup
      funext i
      rw [Submodule.restrictScalars_iSup]
    rw [←r (total s W),w]
  rw [a,d] at h
  exact ⟨_,h.half⟩

end
end Erdos104.Frames


namespace Erdos104.Frames
open Finset Module CapProjectionIX101 CapWide101 CapVal101
open scoped Classical
noncomputable section
variable {γ α : Type} [Fintype γ]

variable {V : Finset α} {p m : ℕ} {d : α → ℕ} {r : Finset α → ℕ} {b : α → α → ℝ}

theorem Ledger.slice (h : Ledger V p d r b) {S : Finset α} (hs:S⊆V)
    (drop : m + 2*r S ≤ 2*∑ i∈S,d i) :
    (m:ℝ) ≤ 2*∑ x∈S.offDiag,b x.1 x.2 := by
  have u : (∑ i∈S,∑ j∈S,b i j) =
      (∑ i∈S,(d i:ℝ)) + ∑ x∈S.offDiag,b x.1 x.2 := by
    rw [←sum_product S S (fun x => b x.1 x.2),←diag_union_offDiag,
      sum_union (disjoint_diag_offDiag _),sum_diag]
    exact congrArg (·+_) (sum_congr rfl (fun i hi => h.diag i (hs hi)))
  have a := h.localBound S hs
  rw [u] at a
  have t : (m:ℝ) + 2*r S ≤ 2*∑ i∈S,(d i:ℝ) := by exact_mod_cast drop
  linarith only [a,t]

def Unique {E : Type} (H : Finset E) (s : E → Finset α) :=
  ∀ e∈H, ∀ f∈H, ∀ x y : α, x ≠ y →
    x ∈ s e → y ∈ s e → x ∈ s f → y ∈ s f → e = f

theorem Ledger.bound_records {E : Type} {H : Finset E} {s : E → Finset α}
    (h : Ledger V p d r b) (uq : Unique H s) (inc : ∀ e∈H,s e⊆V)
    (pos : 0<m) (cap : ∀ i∈V,d i≤2*m)
    (drop : ∀ e∈H,m+2*r (s e) ≤ 2*∑ i∈s e,d i) : p * H.card ≤ 8 * V.card^2 := by
  let f := fun x : α×α => b x.1 x.2
  have dis : (H:Set E).PairwiseDisjoint (fun e => (s e).offDiag) := by
    intro e he d hd ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,c,u⟩ := mem_offDiag.mp hx
    obtain ⟨z,w,_⟩ := mem_offDiag.mp hy
    exact ne (uq e he d hd _ _ u a c z w)
  have i : H.biUnion (fun e => (s e).offDiag) ⊆ V ×ˢ V := by
    intro x hx
    obtain ⟨e,he,r⟩ := mem_biUnion.mp hx
    obtain ⟨a,c,_⟩ := mem_offDiag.mp r
    exact mem_product.mpr ⟨inc e he a,inc e he c⟩
  have l := sum_le_sum_of_subset_of_nonneg (f:=f) i (fun _ _ _ => h.nn _ _)
  rw [sum_biUnion dis,sum_product] at l
  have a : ∑ _∈H,(m:ℝ) ≤ 2 * ∑ j∈V,∑ k∈V,b j k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ)≤2))
    rw [mul_sum]
    exact sum_le_sum (fun e he => h.slice (inc e he) (drop e he))
  rw [sum_const,nsmul_eq_mul] at a
  have c : (∑ i∈V,(d i:ℝ)) ≤ ∑ _∈V,2*(m:ℝ) :=
    sum_le_sum (fun i hi => by exact_mod_cast cap i hi)
  rw [sum_const,nsmul_eq_mul] at c
  have v := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) p)
  have e := mul_le_mul_of_nonneg_left c (by positivity : 0≤2*(V.card:ℝ))
  have t : (p:ℝ) * H.card ≤ 8 * (V.card:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast pos : 0<(m:ℝ))
    linarith only [h.bound,v,e]
  exact_mod_cast t

end
end Erdos104.Frames


namespace Erdos104.Frames
open Finset Module CapProjectionIX101 CapWide101 CapVal101
open scoped Classical
noncomputable section
variable {γ α : Type} [Fintype γ]

variable {E A β : Type} [AddCommGroup E] [Module ℂ E]
  {V : Finset α} {p m : ℕ} {W : α → Submodule ℂ E}

theorem total_embed (S : Finset α) (Z : α → Submodule ℂ E) :
    total S Z = ⨆ i:S, Z i.val := by
  ext x
  rw [total,iSup_subtype]

theorem finite_total [∀ i,FiniteDimensional ℂ (W i)] (V : Finset α) :
    FiniteDimensional ℂ (total V W) := by
  rw [total_embed]
  exact Submodule.finiteDimensional_iSup _

theorem grouped [Fintype β] (f : α → β)
    (groups : ∀ j,Apart (V.filter fun i => f i=j) W)
    (many : p*Fintype.card β ≤ V.card) (hp : 0<p)
    [∀ i,FiniteDimensional ℂ (W i)]
    {H : Finset A} {s : A → Finset α}
    (uq : Unique H s) (inc : ∀ e∈H,s e⊆V)
    (pos : 0<m) (cap : ∀ i∈V,finrank ℂ (W i)≤2*m)
    (drop : ∀ e∈H,m+2*finrank ℂ (total (s e) W) ≤ 2*∑ i∈s e,finrank ℂ (W i)) :
    p * H.card ≤ 8 * V.card^2 := by
  let T := total V W
  let : FiniteDimensional ℂ T := finite_total _
  let Z := fun i => (W i).comap T.subtype
  have g (j) : Apart (V.filter fun i => f i=j) Z := by
    intro x k h
    have e := congrArg T.subtype h
    rw [map_sum,map_zero] at e
    exact fun i => Subtype.ext (groups j (fun r => (x r).val) k e i)
  obtain ⟨b,l⟩ := complex_ledger f g many hp
  have w (i) (hi:i∈V) : (Z i).map T.subtype = W i := by
    rw [show Z i = (W i).comap T.subtype from rfl,Submodule.map_comap_subtype]
    exact inf_eq_right.mpr (into_total W hi)
  have t (i) (hi:i∈V) : finrank ℂ (Z i) = finrank ℂ (W i) := by
    have u := (Submodule.equivMapOfInjective _ T.subtype_injective (Z i)).finrank_eq
    rw [w i hi] at u
    exact u
  apply l.bound_records uq inc pos
  · intro i hi
    rw [t i hi]
    exact cap i hi
  intro e he
  have w' : (total (s e) Z).map T.subtype = total (s e) W := by
    rw [total_embed,total_embed,Submodule.map_iSup]
    exact congrArg iSup (funext fun i => w i.val (inc _ he i.property))
  have u := (Submodule.equivMapOfInjective _ T.subtype_injective (total (s e) Z)).finrank_eq
  rw [w'] at u
  rw [u,sum_congr rfl (fun i hi => t i (inc _ he hi))]
  exact drop e he

end
end Erdos104.Frames


namespace Erdos104.Frames
open Finset Module CapProjectionIX101 CapWide101 CapVal101
open scoped Classical
noncomputable section
variable {γ α : Type} [Fintype γ]

variable {E B : Type} [AddCommGroup E] [Module ℂ E]
    {S : Finset α} {W : α → Submodule ℂ E}

def collect (S : Finset α) (W : α → Submodule ℂ E) :
    ((i:S) → W i.val) →ₗ[ℂ] E :=
  ∑ i:S,(W i.val).subtype.comp (LinearMap.proj i)

theorem collect_apply (x : (i:S) → W i.val) :
    collect S W x = ∑ i:S, (x i).val := by
  rw [collect,LinearMap.sum_apply]
  rfl

theorem collect_spans : total S W ≤ (collect S W).range := by
  apply iSup_le
  intro i
  apply iSup_le
  intro hi x hx
  let j : S := ⟨i,hi⟩
  refine ⟨Pi.single j (⟨x,hx⟩:W j.val),?_⟩
  rw [collect_apply,sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro k _ ne
    rw [Pi.single_eq_of_ne ne]
    rfl
  · intro m;exact (m (mem_univ _)).elim

theorem discount [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [∀ i,FiniteDimensional ℂ (W i)] (f : S → B →ₗ[ℂ] E)
    (inside : ∀ i:S, ∀ x, f i x ∈ W i.val)
    (balances : ∀ x, ∑ i:S,f i x=0)
    (detect : ∀ x, (∀ i:S, f i x=0) → x=0) :
    finrank ℂ B + finrank ℂ (total S W) ≤ ∑ i∈S,finrank ℂ (W i) := by
  let D := (i:S) → W i.val
  let C := collect S W
  let G : B →ₗ[ℂ] D := LinearMap.pi fun i => (f i).codRestrict _ (inside i)
  have z (x:B) : G x∈C.ker := LinearMap.mem_ker.mpr
    ((collect_apply (G x)).trans (balances x))
  have gi : Function.Injective (G.codRestrict _ z) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have h : G x=0 := congrArg Subtype.val hx
    exact detect x (fun i => congrArg Subtype.val (congrFun h i))
  have le := LinearMap.finrank_le_finrank_of_injective gi
  have u : finrank ℂ (total S W) ≤ finrank ℂ C.range := Submodule.finrank_mono collect_spans
  have t := LinearMap.finrank_range_add_finrank_ker (K:=ℂ) (V:=D) (V₂:=E) C
  have m : finrank ℂ D = ∑ i∈S,finrank ℂ (W i) := by
    unfold D
    rw [finrank_pi_fintype ℂ (M:=fun i:S => ↥(W i.val))]
    exact sum_coe_sort S (fun i => finrank ℂ (W i))
  omega

end
end Erdos104.Frames


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

variable {I J β α : Type} [Fintype J] [Fintype β] {G : α → Type} [∀ i,Fintype (G i)]
    {A : Finset F} {K L B : ℕ} {V : Submodule ℂ (I→F)} {b : β→F} {g : (i:α)→G i→F}

def Separated (a : J → F) (h : ℕ) :=
  ∀ x:J→F, (∀ j,height (x j)≤h) → ∑ j,a j*x j=0 → x=0

def batch (V : Submodule ℂ (I→F)) (a : J→F) :
    (J→V) →ₗ[ℂ] (I→F) :=
  LinearMap.pi fun i => ∑ j, (LinearMap.mulLeft ℂ (a j)).comp
    ((LinearMap.proj i).comp (V.subtype.comp (LinearMap.proj j)))

omit [Algebra RF F] [IsScalarTower ℂ RF F] [FiniteDimensional RF F] in
theorem batch_at (a:J→F) (x:J→V) (i:I) : batch V a x i = ∑ j,a j*(x j).val i := by
  change (∑ j, (LinearMap.mulLeft ℂ (a j)).comp
    ((LinearMap.proj i).comp (V.subtype.comp (LinearMap.proj j)))) x = _
  rw [LinearMap.sum_apply]
  rfl

omit [IsScalarTower ℂ RF F] in
theorem Packet.direct (p : Packet V A K L B) {a:J→F}
    (small : Fintype.card J≤L) (sep : Separated a (48*(L*K)*B))
    (x:J→V) (h : batch V a x=0) : x=0 := by
  let M : (J→F) →ₗ[F] F := ∑ j,(LinearMap.mulLeft F (a j)).comp (LinearMap.proj j)
  have eq (c : J→F) : M c = ∑ j,a j*c j := by
    unfold M
    rw [LinearMap.sum_apply]
    rfl
  have n (c:J→F) (hc:c∈M.ker) (k : ∀ j,height (c j)≤48*(L*K)*B) : c=0 :=
    sep c k ((eq c).symm.trans (LinearMap.mem_ker.mp hc))
  have i := p.separates J M.ker small n (fun i j => (x j).val i)
    (fun j => (x j).property) (fun i => by
      rw [LinearMap.mem_ker,eq]
      exact (batch_at a x i).symm.trans (congrFun h i))
  exact funext fun j => Subtype.ext (funext fun t => congrFun (congrFun i t) j)

abbrev Pack (β : Type) {α : Type} (G : α → Type) (S : Finset α) :=
  β ⊕ ((i:S) × G i.val)

def block (b : β→F) (g : (i:α)→G i→F) (S : Finset α) : Pack β G S → F :=
  Sum.elim b (fun v => g v.1.val v.2)

def project (V : Submodule ℂ (I→F)) (b : β→F) (a:J→F) :=
  (batch V b).range.mkQ.comp (batch V a)

omit [IsScalarTower ℂ RF F] in
theorem Packet.apart (p : Packet V A K L B) {S: Finset α}
    (small : Fintype.card (Pack β G S) ≤ L)
    (sep : Separated (block b g S) (48*(L*K)*B)) (x : (i:S)→G i.val → V)
    (z : ∑ i:S,project V b (g i.val) (x i) = 0) : ∀ i:S, x i=0 := by
  simp only [project,LinearMap.comp_apply] at z
  rw [←map_sum,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at z
  obtain ⟨w,r⟩ := z
  let y : Pack β G S → V := Sum.elim (-w) fun i => x i.1 i.2
  have k : batch V (block b g S) y=0 := by
    funext i
    rw [batch_at,Fintype.sum_sum_type,Fintype.sum_sigma]
    change ∑ j,b j*((-w) j).val i + ∑ v:S,∑ j,g v.val j*(x v j).val i=0
    rw [←batch_at,map_neg,r]
    simp only [Pi.neg_apply,Finset.sum_apply,batch_at,neg_add_cancel]
  have n := p.direct small sep y k
  exact fun v => funext fun j => congrFun n (.inr ⟨v,j⟩)

end
end Erdos104.A1


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

variable {I J β α : Type} [Fintype J] [Fintype β] {G : α → Type} [∀ i,Fintype (G i)]
    {A : Finset F} {K L B : ℕ} {V : Submodule ℂ (I→F)} {b : β→F} {g : (i:α)→G i→F}

def shiftVector {W : Submodule ℂ (I→F)} {a : J→F}
    (h : ∀ j, ∀ w∈W, a j • w ∈ V) : W →ₗ[ℂ] (J→V) :=
  LinearMap.pi fun j => (a j • W.subtype).codRestrict _ fun w => h j w w.property

omit [Algebra RF F] [IsScalarTower ℂ RF F] [FiniteDimensional RF F] in
theorem move {S:Finset α} {a:β→F} {c:(i:S) → G i.val → F} {W : Submodule ℂ (I→F)}
    (ha : ∀ j,∀ w∈W, a j • w ∈ V)
    (hc : ∀ i:S,∀ j,∀ w∈W, c i j • w ∈ V)
    (rel : (∑ j,b j*a j)+(∑ i:S,∑ j,g i.val j * c i j)=0) (w:W) :
    ∑ i:S,project V b (g i.val) (shiftVector (hc i) w) = 0 := by
  simp only [project,LinearMap.comp_apply]
  rw [←map_sum,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine ⟨-(shiftVector ha w),?_⟩
  rw [map_neg]
  funext k
  rw [Pi.neg_apply,batch_at,Finset.sum_apply]
  simp only [batch_at]
  change - (∑ j,b j*(a j*w.val k)) = ∑ i:S,∑ j,g i.val j*(c i j*w.val k)
  have z := congrArg (· * w.val k) (neg_eq_of_add_eq_zero_right rel)
  simpa only [neg_mul,sum_mul,mul_assoc] using z

omit [Algebra RF F] [IsScalarTower ℂ RF F] [FiniteDimensional RF F] in
theorem canSee {S:Finset α} {c:(i:S) → G i.val → F} {W : Submodule ℂ (I→F)}
    (hc : ∀ i:S,∀ j,∀ w∈W, c i j • w ∈ V)
    (inj : ∀ i:S,Function.Injective (project V b (g i.val)))
    (sense : ∃ i:S,∃ j,c i j≠0) (w:W)
    (e : ∀ i:S,project V b (g i.val) (shiftVector (hc i) w)=0) : w=0 := by
  obtain ⟨i,j,nj⟩ := sense
  have z := inj i ((e i).trans (map_zero _).symm)
  have q : c i j • w.val = 0 := congrArg Subtype.val (congrFun z j)
  exact Subtype.ext ((smul_eq_zero.mp q).resolve_left nj)

omit [IsScalarTower ℂ RF F] in
theorem Packet.injection (p : Packet V A K L B) {S: Finset α}
    (small : Fintype.card (Pack β G S) ≤ L)
    (sep : Separated (block b g S) (48*(L*K)*B)) (i:α) (hi:i∈S) :
    Function.Injective (project V b (g i)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  let j : S := ⟨i,hi⟩
  let y : (v:S)→G v.val → V := Pi.single j x
  have h₀ : y j=x := by unfold y;rw [Pi.single_eq_same]
  have h₁ (v:S) (h:v≠j) : y v=0 := by unfold y;rw [Pi.single_eq_of_ne h]
  have e : ∑ v:S,project V b (g v.val) (y v) = 0 := by
    rw [sum_eq_single j]
    · rw [h₀]
      exact hx
    · intro v _ h
      rw [h₁ v h,map_zero]
    · intro h;exact (h (mem_univ _)).elim
  exact (h₀).symm.trans (p.apart small sep y e j)

end
end Erdos104.A1


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

variable {I J β α : Type} [Fintype J] [Fintype β] {G : α → Type} [∀ i,Fintype (G i)]
    {A : Finset F} {K L B : ℕ} {V : Submodule ℂ (I→F)} {b : β→F} {g : (i:α)→G i→F}

open Frames

def envelope (V : Submodule ℂ (I→F)) (b : β→F) (g : (i:α)→G i→F) (i:α) :=
  (project V b (g i)).range

omit [IsScalarTower ℂ RF F] in
theorem Packet.bundle (p : Packet V A K L B) {S : Finset α}
    (small : Fintype.card (Pack β G S) ≤ L)
    (sep : Separated (block b g S) (48*(L*K)*B)) : Apart S (envelope V b g) := by
  intro x hx z
  choose w hw using fun i:S =>
    (show ∃ w,project V b (g i.val) w=x i from hx i)
  have e := p.apart small sep w (by simpa only [hw] using z)
  intro i
  exact (hw i).symm.trans (by rw [e i,map_zero])

omit [IsScalarTower ℂ RF F] in
theorem Packet.drop (p : Packet V A K L B) {S:Finset α}
    (inj : ∀ i∈S,Function.Injective (project V b (g i)))
    (size : Fintype.card (Pack β G S) ≤ K)
    (a : Pack β G S → F) (v : ∀ j,a j∈A)
    (light : ∀ j,height (a j)≤B)
    (rel : ∑ j,block b g S j*a j=0)
    (sense : ∃ i:S,∃ j,a (.inr ⟨i,j⟩)≠0) :
    finrank ℂ V + 2*finrank ℂ (total S (envelope V b g)) ≤
      2*∑ i∈S,finrank ℂ (envelope V b g i) := by
  let : FiniteDimensional ℂ V := p.finite
  let : ∀ i,FiniteDimensional ℂ (envelope V b g i) := fun i => by
    unfold envelope
    infer_instance
  obtain ⟨W,w,t,h⟩ := p.preservation (univ.image a)
    (by rintro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact v _)
    (card_image_le.trans (by rw [card_univ];exact size))
    (by rintro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact light _)
  let : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le w
  let c : (i:S)→G i.val→F := fun i j => a (.inr ⟨i,j⟩)
  let d : β→F := fun j => a (.inl j)
  have hc (i:S) (j) : ∀ w∈W,c i j • w∈V := h _ (mem_image_of_mem a (mem_univ _))
  have hd (j:β) : ∀ w∈W,d j • w∈V := h _ (mem_image_of_mem a (mem_univ _))
  rw [Fintype.sum_sum_type,Fintype.sum_sigma] at rel
  let f := fun i:S => (project V b (g i.val)).comp (shiftVector (hc i))
  have r := discount (W:=envelope V b g) f (fun i x => ⟨_,rfl⟩)
    (move (b:=b) (g:=g) hd hc rel)
    (canSee hc (fun i => inj _ i.property) sense)
  omega

end
end Erdos104.A1


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

variable {I J β α : Type} [Fintype J] [Fintype β] {G : α → Type} [∀ i,Fintype (G i)]
    {A : Finset F} {K L B : ℕ} {V : Submodule ℂ (I→F)} {b : β→F} {g : (i:α)→G i→F}

open Frames

variable {E β' : Type} [Fintype β'] {H : Finset E} {s : E → Finset α}
          {X : Finset α} {r : ℕ}

def Limited (b : β→F) (g : (i:α)→G i→F) (B : ℕ) (S : Finset α) :=
  ∃ a : Pack β G S → F, (∀ j,height (a j) ≤ B) ∧
    ∑ j,block b g S j*a j=0 ∧ (∃ i:S,∃ j,a (.inr ⟨i,j⟩)≠0)

theorem many_groups (f : α → β') (size : ∀ i∈X,Fintype.card (G i)≤2)
    (width : ∀ j,Fintype.card (Pack β G (X.filter fun i => f i=j)) ≤ L)
    (sep : ∀ j,Separated (block b g (X.filter fun i => f i=j)) (48*(L*K)*B))
    (many : r*Fintype.card β' ≤ X.card) (rp : 0<r)
    (uq : Unique H s) (inc : ∀ e∈H,s e⊆X)
    (short : ∀ e∈H,Fintype.card (Pack β G (s e)) ≤ K)
    (paid : ∀ e∈H,Limited b g B (s e))
    (hk : 0<K) (hl : 0<L) (z:F) (hz : 0<height z) (bz : height z≤B) :
    r * H.card ≤ 8 * X.card^2 := by
  choose a light rel sense using fun e:H => paid e.val e.property
  let A := H.attach.biUnion (fun e:H => univ.image (a e))
  obtain ⟨u,V,p⟩ := packet A K L B hk hl z hz bz
  let : FiniteDimensional ℂ V := p.finite
  let : ∀ i,FiniteDimensional ℂ (envelope V b g i) := fun i => by
    unfold envelope
    infer_instance
  have inj (i) (hi:i∈X) : Function.Injective (project V b (g i)) :=
    p.injection (width (f i)) (sep (f i)) i (mem_filter.mpr ⟨hi,rfl⟩)
  apply grouped f (fun j => p.bundle (width j) (sep j)) many rp uq inc p.pos
  · intro i hi
    refine (LinearMap.finrank_range_le (project V b (g i))).trans ?_
    rw [pi_dim]
    exact Nat.mul_le_mul_right _ (size i hi)
  intro e he
  let t:H := ⟨e,he⟩
  apply p.drop (fun i hi => inj i (inc _ he hi)) (short e he) (a t) _ (light t) (rel t) (sense t)
  intro j
  exact mem_biUnion.mpr ⟨t,mem_attach _ _,mem_image_of_mem (a t) (mem_univ j)⟩

end
end Erdos104.A1

#print axioms Erdos104.A1.many_groups
