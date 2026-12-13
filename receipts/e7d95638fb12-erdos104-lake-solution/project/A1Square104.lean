import A1Generic104

/-! Finite residue specialization and determinant budgets. -/

namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

variable {p : Spot F} {x y : F} {a b : ℂ}

def reg (p : Spot F) : Subring F where
  carrier := {x | At (ordAt p) x 0}
  zero_mem' := At.zero _ _
  one_mem' := .inr (ordAt p).one.ge
  add_mem' := At.add
  neg_mem' := At.neg
  mul_mem' := fun h g => (At.mul h g).lower (by decide)

omit [Algebra ℂ F] [IsScalarTower ℂ RF F] in
theorem regAt {x : F} : x ∈ reg p ↔ At (ordAt p) x 0 := Iff.rfl

theorem const_ord (p : Spot F) (z : ℂ) : (ordAt p).ord (coeff F z)=0 := by
  by_cases e : coeff F z=0
  · rw [e];exact ord_zero (functionPlaces F p)
  exact zero_height_orders (ffDiv F) e (constant_zero F z) p

theorem regConstant (p : Spot F) (z : ℂ) : coeff F z ∈ reg p :=
  regAt.mpr (.inr (const_ord p z).ge)

def Reduces (p : Spot F) (x : F) (a : ℂ) := At (ordAt p) (x-coeff F a) 1

omit [IsScalarTower ℂ RF F] in
theorem constant_red (p : Spot F) (z : ℂ) : Reduces p (coeff F z) z :=
  .inl (sub_self _)

theorem Reduces.regular (r : Reduces p x a) : x ∈ reg p := by
  have t := r.lower (show (0:ℤ)≤1 by decide)
  have e := t.add (regAt.mp (regConstant p a))
  rw [sub_add_cancel] at e
  exact e

theorem Reduces.unique (r : Reduces p x a) (s : Reduces p x b) : a=b := by
  have t := r.sub s
  rw [sub_sub_sub_cancel_left,←map_sub] at t
  obtain h|h := t
  · exact (sub_eq_zero.mp ((map_eq_zero_iff _ (coeff F).injective).mp h)).symm
  rw [const_ord] at h
  omega

omit [IsScalarTower ℂ RF F] in
theorem Reduces.plus (r : Reduces p x a) (s : Reduces p y b) :
    Reduces p (x+y) (a+b) := by
  unfold Reduces
  rw [map_add,add_sub_add_comm]
  exact r.add s

theorem Reduces.times (r : Reduces p x a) (s : Reduces p y b) :
    Reduces p (x*y) (a*b) := by
  unfold Reduces
  rw [map_mul,show x*y-coeff F a*coeff F b =
    (x-coeff F a)*y+coeff F a*(y-coeff F b) by ring]
  exact ((r.mul (regAt.mp s.regular)).lower (by decide)).add
    (((regAt.mp (regConstant p a)).mul s).lower (by decide))

theorem reduces_exists (h : x ∈ reg p) : ∃ a, Reduces p x a := by
  by_cases r : At (ordAt p) x 1
  · exact ⟨0,by rw [Reduces,map_zero,sub_zero];exact r⟩
  have nx : x≠0 := fun e => r (.inl e)
  have u := (regAt.mp h).resolve_left nx
  have v : ¬1 ≤ (ordAt p).ord x := fun t => r (.inr t)
  have w : (ordAt p).ord x=0 := by omega
  obtain ⟨c,g⟩ := one_step p nx one_ne_zero (w.trans (ordAt p).one.symm)
  change At (ordAt p) (x-coeff F c*1) ((ordAt p).ord x+1) at g
  rw [w,mul_one,zero_add] at g
  exact ⟨c,g⟩

def atPoint (p : Spot F) : reg p →+* ℂ where
  toFun x := (reduces_exists x.property).choose
  map_zero' := (reduces_exists ((0:reg p).property)).choose_spec.unique
    (by rw [Reduces,map_zero];exact .inl (sub_self _))
  map_one' := (reduces_exists ((1:reg p).property)).choose_spec.unique
    (by rw [Reduces,map_one];exact .inl (sub_self _))
  map_add' x y := (reduces_exists (x+y).property).choose_spec.unique
    ((reduces_exists x.property).choose_spec.plus (reduces_exists y.property).choose_spec)
  map_mul' x y := (reduces_exists (x*y).property).choose_spec.unique
    ((reduces_exists x.property).choose_spec.times (reduces_exists y.property).choose_spec)

theorem atPoint_spec (p : Spot F) (x : reg p) :
    Reduces p x.val (atPoint p x) := (reduces_exists x.property).choose_spec

theorem atPoint_zero {x : reg p} (h : atPoint p x=0) :
    At (ordAt p) x.val 1 := by
  have t := atPoint_spec p x
  rw [Reduces,h,map_zero,sub_zero] at t
  exact t

variable {D : Allow F}

theorem regular (hp : D p=0) (x : win D) : x.val ∈ reg p := by
  have t : At (ordAt p) x.val (-(D p:ℤ)) := x.property p
  rw [hp,Nat.cast_zero,neg_zero] at t
  exact t

def atWin (hp : D p=0) : win D →ₗ[ℂ] ℂ where
  toFun x := atPoint p ⟨_,regular hp x⟩
  map_add' x y := map_add (atPoint p) ⟨_,regular hp x⟩ ⟨_,regular hp y⟩
  map_smul' c x := by
    change atPoint p ⟨_,regular hp (c • x)⟩ = c*atPoint p ⟨_,regular hp x⟩
    apply (atPoint_spec p _).unique
    change Reduces p (c • x.val) _
    rw [Algebra.smul_def]
    exact (constant_red p c).times (atPoint_spec p ⟨_,regular hp x⟩)

theorem atWin_mul (hp : D p=0) {c : F} (hc : c∈reg p) {x y : win D}
    (e : y.val=c*x.val) :
    atWin hp y = atPoint p ⟨c,hc⟩ * atWin hp x := by
  change atPoint p ⟨_,regular hp y⟩ = _ * atPoint p ⟨_,regular hp x⟩
  rw [←map_mul]
  exact congrArg _ (Subtype.ext e)

end
end Erdos104.A1


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

variable {D : Allow F} {I J T : Type} [Fintype J]

theorem product_win (y : I → win D) (s : Finset I) :
    ∏ i∈s, (y i).val ∈ win (s.card • D) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,card_empty,zero_smul]
    exact fun p => .inr (by change -((0:Allow F) p:ℤ) ≤ (ordAt p).ord 1; simp)
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,succ_nsmul,add_comm]
    intro p
    apply (At.mul ((y i).property p) (ih p)).lower
    simp only [Finsupp.add_apply,Nat.cast_add]
    omega

def sq (Y : J → J → win D) : Matrix J J F := Matrix.of fun i j => (Y i j).val
def residue {p : Spot F} (hp : D p=0) (Y : J → J → win D) : Matrix J J ℂ :=
  Matrix.of fun i j => atWin hp (Y i j)

theorem sq_cost (Y : J → J → win D) :
    height (sq Y).det ≤ Fintype.card J * Finsupp.degree D := by
  have m : (sq Y).det ∈ win (Fintype.card J • D) := by
    rw [Matrix.det_apply']
    apply Submodule.sum_mem
    intro σ _
    rw [←map_intCast (coeff F)]
    change algebraMap ℂ F _ * _ ∈ _
    rw [← Algebra.smul_def]
    apply Submodule.smul_mem
    have u := product_win (fun j => Y (σ j) j) univ
    rw [card_univ] at u
    exact u
  simpa only [map_nsmul,smul_eq_mul] using cost m

theorem vanish {p : Spot F} {hp : D p=0} {Y : J → J → win D}
    (h : (residue hp Y).det=0) : At (ordAt p) (sq Y).det 1 := by
  let A : Matrix J J (reg p) := Matrix.of fun i j => ⟨_,regular hp (Y i j)⟩
  have z : atPoint p A.det = 0 := by rw [RingHom.map_det];exact h
  have a : A.det.val = (sq Y).det := (reg p).subtype.map_det A
  rw [←a]
  exact atPoint_zero z

omit [Algebra ℂ F] [IsScalarTower ℂ RF F] in
theorem zero_budget {x : F} (nx : x≠0) (u : T ↪ Spot F) (s : Finset T)
    (all : ∀ t∈s, At (ordAt (u t)) x 1) : s.card ≤ height x := by
  have z := credit_le (ffDiv F) (nodup_toList (s.map u)) nx
  change ((s.map u).toList.map (fun w => ((ordAt w).ord x).toNat)).sum ≤ _ at z
  rw [←List.sum_toFinset _ (nodup_toList _),toList_toFinset,sum_map] at z
  refine le_trans ?_ z
  calc
    s.card = ∑ _∈s, (1:ℕ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have := (all i hi).resolve_left nx
      omega

end
end Erdos104.A1


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

variable {D : Allow F} {I J T : Type} [Fintype I] [Fintype J] [Fintype T]

def unpack (Y : I → J → win D) (i : I) (j : J) := (Y i j).val
def carrier (Y : I → J → win D) := Submodule.span F (Set.range (unpack Y))

def minor (Y : I → J → win D) {s : Finset J} (h : s ↪ I) : s → s → win D :=
  fun i j => Y (h j) i.val

variable {K : Type} [Fintype K]
def delta (Y : K → K → win D) : F := (sq Y).det
def deltaAt {p : Spot F} (hp : D p=0) (Y : K → K → win D) : ℂ := (residue hp Y).det

omit [Fintype I] [Fintype J] [Fintype T] in
theorem delta_nonzero {Y : K → K → win D} (h : LinearIndependent F (sq Y).col) :
    delta Y ≠ 0 := by
  rw [delta,←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_injective_iff_isUnit,
      Matrix.mulVec_injective_iff]
  exact h

omit [Fintype I] [Fintype J] [Fintype T] in
theorem delta_full {Y : K → K → win D} {p : Spot F} {hp : D p=0}
    (h : deltaAt hp Y ≠ 0) : Function.Surjective (residue hp Y).mulVec := by
  rw [deltaAt,←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_surjective_iff_isUnit] at h
  exact h

theorem square (Y : I → J → win D) :
    ∃ (s : Finset J) (h : s ↪ I), s.card=finrank F (carrier Y) ∧
      Submodule.span F (Set.range (unpack Y ∘ h)) = carrier Y ∧
      delta (minor Y h)≠0 := by
  let U := carrier Y
  let f : J → U →ₗ[F] F := fun j => (LinearMap.proj j).comp U.subtype
  obtain ⟨s,p⟩ := pivots f (by
    intro x h
    exact Subtype.ext (funext fun j => h j (mem_univ _)))
  obtain ⟨κ,a,ha,r,b⟩ := exists_linearIndependent' F (unpack Y)
  let := Fintype.ofInjective a ha
  have c : Fintype.card s = Fintype.card κ := by
    rw [Fintype.card_coe,p.size,←finrank_span_eq_card b,r]
    rfl
  let e := Fintype.equivOfCardEq c
  let h : s ↪ I := ⟨a ∘ e,ha.comp e.injective⟩
  have w : Set.range (unpack Y ∘ h) = Set.range (unpack Y ∘ a) :=
    e.surjective.range_comp (unpack Y ∘ a)
  refine ⟨s,h,p.size,?_,?_⟩
  · rw [w];exact r
  apply delta_nonzero
  let L : (J→F) →ₗ[F] (s→F) := LinearMap.pi (fun j:s => LinearMap.proj j.val)
  have t : Set.InjOn L ↑(Submodule.span F (Set.range (unpack Y ∘ a))) := by
    rw [r]
    intro x hx y hy eq
    let z : U := ⟨x-y,U.sub_mem hx hy⟩
    have hz := p.detect z (fun j hj => sub_eq_zero.mpr (congrFun eq ⟨j,hj⟩))
    exact sub_eq_zero.mp (congrArg Subtype.val hz)
  exact (b.map_injOn L t).comp _ e.injective

omit [Fintype J] in
theorem solve {Y : I → J → win D} {s : Finset J} {h : s ↪ I}
    {p : Spot F} {hp : D p=0} (r : deltaAt hp (minor Y h)≠0)
    (z : s → ℂ) : ∃ v : I → ℂ, ∀ j:s, ∑ i, v i * atWin hp (Y i j) = z j := by
  obtain ⟨x,hx⟩ := delta_full r z
  refine ⟨Function.extend h x (fun _ => 0),fun j => ?_⟩
  apply Eq.trans _ (congrFun hx j)
  symm
  change ∑ k:s, atWin hp (Y (h k) j.val) * x k = _
  apply Fintype.sum_of_injective h h.injective
  · intro i hi
    rw [Function.extend_apply' _ _ i hi,zero_mul]
  · intro k
    rw [h.injective.extend_apply,mul_comm]

omit [Fintype J] in
theorem independent_points {Y : I → J → win D} {s : Finset J} {h : s ↪ I}
    (r : delta (minor Y h)≠0) (p : T ↪ Spot F) (hp : ∀ t,D (p t)=0) :
    ∃ g : Finset T, Fintype.card T ≤ g.card + s.card * Finsupp.degree D ∧
      ∀ z : g → s → ℂ, ∃ v : T × I → ℂ, ∀ t:g, ∀ j:s,
        ∑ i, v (t.val,i) * atWin (hp t.val) (Y i j.val) = z t j := by
  let test (t:T) := deltaAt (hp t) (minor Y h)≠0
  let g := univ.filter test
  let b := univ.filter (fun t => ¬ test t)
  have van (t) (ht : t∈b) : At (ordAt (p t)) (delta (minor Y h)) 1 := by
    have nh : ¬test t := (mem_filter.mp ht).2
    apply vanish (Y:=minor Y h) (hp:=hp t)
    by_contra r'
    exact nh r'
  have q := zero_budget r p b van
  have v₀ := sq_cost (minor Y h)
  rw [Fintype.card_coe] at v₀
  have le := q.trans v₀
  refine ⟨g,?_,fun z => ?_⟩
  · have e : g.card + b.card = Fintype.card T :=
      (card_filter_add_card_filter_not test).trans card_univ
    omega
  choose v hv using (fun t:g => solve (hp:=hp t) (Y:=Y) (h:=h)
    (mem_filter.mp t.property).2 (z t))
  refine ⟨fun w => if a : w.1 ∈ g then v ⟨w.1,a⟩ w.2 else 0,?_⟩
  intro t j
  simpa only [dif_pos t.property] using hv t j

end
end Erdos104.A1

#print axioms Erdos104.A1.independent_points
