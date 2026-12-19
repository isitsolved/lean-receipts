import CapBalanceIX101

/- Pivoted greedy frame for a contracting linear map. The independent
chart coordinates are bounded by one, and the squared pivot sizes
are decreasing. -/
namespace CapProjectionIX101
open Lean.Grind Classical CapVal101 CapWindowIX101 CapAD101
open CapWide101 (cnt cnt_zero cnt_succ cnt_add cnt_mul cnt_nonneg cnt_pos cnt_mono)
noncomputable section
set_option maxHeartbeats 2200000
variable {R β γ α : Type} [Field R] {V : List α} {t : List γ}
  {x y u h : γ → R} {S B : List (γ → R)} {k a w b : R} {n m p : Nat} {L : (γ → R) → γ → R} {H : List (γ → R)} {Y : α → List (γ → R)}

variable {l J : List γ} {F : γ → γ → R} {q : γ → R}


def axis (R : Type) [Field R] (i : γ) : γ → R :=
  fun j => if j=i then 1 else 0

def axes (R : Type) [Field R] (l : List γ) := l.map (axis R)

theorem dot_axis (nd : t.Nodup) {i : γ} (hi : i∈t) (x : γ → R) :
    dot t x (axis R i)=x i := by
  apply Eq.trans (fs_one101 (f:=fun j => x j*axis R i j) nd hi _)
  · simp [axis]; grind
  intro j _ hn
  rw [axis,if_neg hn.symm]
  grind

theorem InSpan.self (t : List γ) (hx : x∈S) : InSpan t S x :=
  fun _ h => h _ hx

theorem InSpan.trans (hx : InSpan t S x) (hy : ∀ y∈S, InSpan t H y) :
    InSpan t H x := fun f hf => hx f (fun _ hm => hy _ hm f hf)

theorem InSpan.drop (hx : InSpan t S x) (hh : InSpan t S h) :
    InSpan t S (dropDir t h x) := by
  intro f hf
  change dot t f (fun i => x i-slope t h x*h i)=0
  rw [dot_subR,hx f hf,hh f hf]
  grind

theorem axis_span (t : List γ) (nd : t.Nodup) (x : γ → R) : InSpan t (axes R t) x := by
  intro f hf
  apply fs_vanish
  intro i hi
  have hz := hf (axis R i) (List.mem_map_of_mem hi)
  rw [dot_axis nd hi] at hz
  rw [hz]; grind

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
open Lean.Grind.OrderedRing (mul_nonneg mul_pos mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right mul_lt_mul_of_pos_left mul_lt_mul_of_pos_right)

theorem drop_action (act : Action t L) (h : γ → R) : Action t (dropDir t h ∘ L) := by
  constructor
  · intro x y k
    dsimp only [Function.comp]
    rw [act.lin]
    funext i
    unfold dropDir slope
    rw [dot_sub]
    grind
  intro u
  obtain ⟨v,hv⟩ := act.adj (dropDir t h u)
  exact ⟨v,fun x => (drop_adjoint t h u (L x)).symm.trans (hv x)⟩

theorem drop_le (t : List γ) (h x : γ → R) :
    dot t (dropDir t h x) (dropDir t h x) ≤ dot t x x := by
  have := mul_nonneg (sq_pos101 (slope t h x)) (dot_pos t h)
  rw [drop_gram t h x x]
  grind

theorem cancel_eq_left {a x y : R} (ha : 0<a) (he : a*x=a*y) : x=y := by
  have h1 := cancel_left (y:=x) (z:=y) ha (by rw [he]; grind)
  have h2 := cancel_left (y:=y) (z:=x) ha (by rw [he]; grind)
  grind

theorem eval_lower (hh : 0<dot t h h) (hx : dot t x h=dot t h h*a) :
    dot t h h * (a*a) ≤ dot t x x := by
  have eq : slope t h x=a := cancel_eq_left hh (by have := slope_cancel t h x; grind)
  have := dot_pos t (dropDir t h x)
  rw [drop_gram t h x x,eq]
  grind

theorem largest {s : List β} (hne : s≠[]) (f : β → R) :
    ∃ i ∈ s, ∀ j ∈ s, f j ≤ f i := by
  induction s with
  | nil => contradiction
  | cons x s ih =>
    by_cases hz : s=[]
    · subst s; exact ⟨x,by simp,by simp⟩
    obtain ⟨y,hy,high⟩ := ih hz
    by_cases h : f x≤f y
    · refine ⟨y,List.mem_cons_of_mem _ hy,?_⟩
      intro z hz'; rcases List.mem_cons.mp hz' with rfl|hm
      · exact h
      · exact high _ hm
    · refine ⟨x,by simp,?_⟩
      intro z hz'; rcases List.mem_cons.mp hz' with rfl|hm
      · grind
      · have := high _ hm; grind

def CoeffRow (t : List γ) (L : (γ → R) → γ → R) (h f : γ → R) :=
  ∀ x : γ → R, dot t (L x) h = dot t h h*dot t f x

theorem norm_coeffs (hL : Action t L) (hh : 0<dot t h h) :
    ∃ f, CoeffRow t L h f := by
  obtain ⟨v,hv⟩ := hL.adj h
  refine ⟨scale (dot t h h)⁻¹ v,?_⟩
  intro x
  have he := Field.inv_mul_cancel (by grind : dot t h h≠0)
  rw [dot_flip,hv,dot_scale]
  grind

theorem coeff_bound (nd : t.Nodup) (hh : 0<dot t h h) {f : γ → R}
    (hf : CoeffRow t L h f) {i : γ} (hi : i∈t)
    (hi' : dot t (L (axis R i)) (L (axis R i)) ≤ dot t h h) :
    -1 ≤ f i ∧ f i ≤ 1 := by
  have he := hf (axis R i)
  rw [dot_axis nd hi] at he
  have hq := eval_lower hh he
  have hu : f i*f i ≤ 1 := cancel_left hh (by grind)
  constructor
  · have := sq_pos101 (f i+1); grind
  · have := sq_pos101 (f i-1); grind

structure Triangular (l : List γ) (F : γ → γ → R) : Prop where
  diag : ∀ i∈l, F i i=1
  below : l.Pairwise (fun i j => F j i=0)
  small : ∀ i∈l, ∀ j∈l, -1 ≤ F i j ∧ F i j ≤ 1

structure Pivot (t l : List γ) (L : (γ → R) → γ → R) (k : R)
    (J : List γ) (q : γ → R) (F : γ → γ → R) : Prop where
  order : J.Perm l
  unit : Triangular J F
  positive : ∀ i∈J, 0<q i ∧ q i≤k
  decreasing : J.Pairwise (fun i j => q j ≤ q i)
  product : vol t ((axes R l).map L)=fp J q
  row : ∀ i ∈ J, ∃ h, InSpan t ((axes R l).map L) h ∧ dot t h h=q i ∧ CoeffRow t L h (F i)


theorem Pivot.extend {a : γ} (nd : t.Nodup) (ha : a∈t) (hs : l ⊆ t) (new : a∉l)
    (hh : 0<dot t (L (axis R a)) (L (axis R a)))
    (bound : dot t (L (axis R a)) (L (axis R a)) ≤ k)
    (largest' : ∀ i∈l, dot t (L (axis R i)) (L (axis R i)) ≤ dot t (L (axis R a)) (L (axis R a)))
    {f : γ → R} (hf : CoeffRow t L (L (axis R a)) f)
    (p : Pivot t l (dropDir t (L (axis R a)) ∘ L)
      (dot t (L (axis R a)) (L (axis R a))) J q F) :
    ∃ q' F', Pivot t (a::l) L k (a::J) q' F' := by
  let h := L (axis R a)
  let A := (axes R l).map L
  have hcons : (axes R (a::l)).map L=h::A := rfl
  have hrest : (axes R l).map (dropDir t h ∘ L)=A.map (dropDir t h) := by
    rw [←List.map_map]
  have hdiag : f a=1 := by
    have hd := hf (axis R a)
    rw [dot_axis nd ha] at hd
    exact cancel_eq_left hh (by grind)
  have hne : ∀ i∈J, i≠a := fun i hi he => new (he ▸ p.order.subset hi)
  have extend : ∀ i∈J, F i a=0 ∧
      ∃ r, InSpan t (h::A) r ∧ dot t r r=q i ∧ CoeffRow t L r (F i) := by
    intro i hi
    obtain ⟨r,hr,req,cf⟩ := p.row _ hi
    change InSpan t ((axes R l).map (dropDir t h ∘ L)) r at hr
    rw [hrest] at hr
    have perp : dot t h r=0 := by
      apply hr
      intro x hx
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      rw [dot_flip,drop_zero]
    have cf' : CoeffRow t L r (F i) := by
      intro x
      have hh' := cf x
      change dot t (fun j => L x j-slope t h (L x)*h j) r=_ at hh'
      rw [dot_sub,perp] at hh'
      grind
    have hzero : F i a=0 := by
      have eq := cf' (axis R a)
      change dot t h r=_ at eq
      rw [dot_axis nd ha,req,perp] at eq
      exact cancel_eq_left (p.positive _ hi).1 (by grind)
    refine ⟨hzero,r,?_,req,cf'⟩
    apply hr.trans
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact (InSpan.self t (List.mem_cons_of_mem _ hz)).drop (InSpan.self t (by simp))
  let q' := fun i => if i=a then dot t h h else q i
  let F' := fun i => if i=a then f else F i
  have qh : q' a=dot t h h := if_pos rfl
  have fh : F' a=f := if_pos rfl
  have qr : ∀ i∈J, q' i=q i := fun i hi => if_neg (hne i hi)
  have fr : ∀ i∈J, F' i=F i := fun i hi => if_neg (hne i hi)
  refine ⟨q',F',List.Perm.cons _ p.order,⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hm
    · rw [fh,hdiag]
    · rw [fr i hm]; exact p.unit.diag _ hm
  · apply List.pairwise_cons.mpr
    constructor
    · intro i hi
      rw [fr _ hi]
      exact (extend _ hi).1
    · exact p.unit.below.imp_of_mem (fun _ hj he => by rw [fr _ hj]; exact he)
  · intro i hi j hj
    rcases List.mem_cons.mp hi with rfl|hi'
    · rw [fh]
      rcases List.mem_cons.mp hj with rfl|hj'
      · rw [hdiag]; grind
      · have hm := p.order.subset hj'
        exact coeff_bound nd hh hf (hs hm) (largest' _ hm)
    · rw [fr i hi']
      rcases List.mem_cons.mp hj with rfl|hj'
      · rw [(extend _ hi').1]; grind
      · exact p.unit.small _ hi' _ hj'
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hm
    · rw [qh]; exact ⟨hh,bound⟩
    · rw [qr _ hm]
      exact ⟨(p.positive _ hm).1,Std.le_trans (p.positive _ hm).2 bound⟩
  · apply List.pairwise_cons.mpr
    constructor
    · intro i hi
      rw [qh,qr _ hi]
      exact (p.positive _ hi).2
    · exact p.decreasing.imp_of_mem (fun hi hj he => by rw [qr _ hi,qr _ hj]; exact he)
  · rw [hcons,vol_cons,fp_cons,qh,←hrest,fp_congr qr,p.product]
  intro i hi
  rw [hcons]
  rcases List.mem_cons.mp hi with rfl|hm
  · rw [qh,fh]
    exact ⟨h,InSpan.self t (by simp),rfl,hf⟩
  rw [qr _ hm,fr _ hm]
  exact (extend _ hm).2


theorem Pivot.reorder (r : Pivot t l L k J q F) {l' : List γ} (perm : l.Perm l') :
    Pivot t l' L k J q F := by
  have hmap := List.Perm.map L (List.Perm.map (axis R) perm)
  refine ⟨r.order.trans perm,r.unit,r.positive,r.decreasing,?_,?_⟩
  · exact (vol_perm t hmap).symm.trans r.product
  intro i hi
  obtain ⟨h,hspan,he,hc⟩ := r.row _ hi
  exact ⟨h,hspan.trans (fun _ hm => InSpan.self _ (hmap.subset hm)),he,hc⟩

theorem pivot_order (nd : t.Nodup) (sub : l ⊆ t) (nl : l.Nodup)
    (act : Action t L) (hv : 0<vol t ((axes R l).map L))
    (bound : ∀ i∈l, dot t (L (axis R i)) (L (axis R i)) ≤ k) :
    ∃ J q F, Pivot t l L k J q F := by
  suffices ∀ n : Nat, ∀ l : List γ, l.length=n → l ⊆ t → l.Nodup →
      ∀ (L : (γ → R) → γ → R) (k : R), Action t L → 0<vol t ((axes R l).map L) →
      (∀ i∈l, dot t (L (axis R i)) (L (axis R i)) ≤ k) →
      ∃ J q F, Pivot t l L k J q F from this _ _ rfl sub nl L k act hv bound
  intro n
  induction n with
  | zero =>
    intro l hl _ _ L k _ _ _
    rw [List.length_eq_zero_iff.mp hl]
    refine ⟨[],fun _ => 0,fun _ _ => 0,List.Perm.refl _,⟨by simp,by simp,by simp⟩,
      by simp,by simp,?_,by simp⟩
    exact (vol_nil t).trans (fp_nil _).symm
  | succ n ih =>
    intro l hl sub' nl' L k act' hv' bound'
    obtain ⟨a,ha,hi⟩ := largest (s:=l) (by intro h; simp [h] at hl)
      (fun i => dot t (L (axis R i)) (L (axis R i)))
    let h := L (axis R a)
    let K := l.erase a
    have hp : l.Perm (a::K) := List.perm_cons_erase ha
    have hp' := List.Perm.map L (List.Perm.map (axis R) hp)
    have hv2 : 0<vol t (h::(axes R K).map L) := by
      rw [←show (axes R (a::K)).map L=h::(axes R K).map L from rfl]
      exact (vol_perm t hp') ▸ hv'
    obtain ⟨hh,tail⟩ := vol_pos_cons hv2
    have subK : K ⊆ t := fun _ hm => sub' (List.mem_of_mem_erase hm)
    have boundK : ∀ i∈K, dot t (L (axis R i)) (L (axis R i)) ≤ dot t h h :=
      fun _ hm => hi _ (List.mem_of_mem_erase hm)
    have hl' : K.length=n := by unfold K; rw [List.length_erase_of_mem ha,hl]; omega
    have rest : 0<vol t ((axes R K).map (dropDir t h ∘ L)) := by rw [←List.map_map]; exact tail
    obtain ⟨J,q,F,pr⟩ := ih K hl' subK (nl'.erase _) _ (dot t h h)
      (drop_action act' h) rest (fun i hm => Std.le_trans (drop_le t h _) (boundK _ hm))
    obtain ⟨f,hf⟩ := norm_coeffs act' hh
    obtain ⟨q',F',ext⟩ := Pivot.extend nd (sub' ha) subK nl'.not_mem_erase
      hh (bound' _ ha) boundK hf pr
    exact ⟨a::J,q',F',ext.reorder hp.symm⟩

theorem Legal.pivot (h : Legal t V (axes R t) Y L) (nd : t.Nodup) :
    ∃ J q F, Pivot t t L 1 J q F :=
  pivot_order nd (List.Subset.refl _) nd h.map h.ambient
    (fun _ hi => h.contract _ (List.mem_map_of_mem hi))

end
end CapProjectionIX101
#print axioms CapProjectionIX101.pivot_order
#print axioms CapProjectionIX101.Legal.pivot
