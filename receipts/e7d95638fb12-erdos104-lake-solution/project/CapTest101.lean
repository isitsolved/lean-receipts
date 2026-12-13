import CapProduct101

/-!
# Two finite discrepancy estimates on the actual shifted dyadic forest

The input is a prepared family of original finite line-pair arrays and
the two actual discounted futures. No limits, integrals, compactness,
or square roots are used. The averages in the position estimate are
supplied numbers satisfying dyadic consistency and Lipschitz bounds.
-/
namespace CapTest101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101 CapProduct101

variable {V I H U R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A : R} {D d m₀ : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v}
  {L G : Tag → R} {a root : Tag}

theorem cross_bound {x y z X Y Z : R} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hy : y*y ≤ x*z) (hY : Y*Y ≤ X*Z) :
    2*y*Y ≤ x*Z+z*X := by
  have h₁ := mul_le (sq_nonneg y) (sq_nonneg Y) hy hY
  have h₂ := OrderedRing.mul_nonneg hx hZ
  have h₃ := OrderedRing.mul_nonneg hz hX
  have h₄ := sq_nonneg (x*Z-z*X)
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (by grind : 0 < 2*y*Y-(x*Z+z*X))
    (by grind : 0 < 2*y*Y+(x*Z+z*X))
  grind

theorem weighted (l : List H) {x y z : H → R} (hx : ∀ i ∈ l, 0 ≤ x i)
    (hz : ∀ i ∈ l, 0 ≤ z i) (hy : ∀ i ∈ l, y i*y i ≤ x i*z i) :
    mass l y*mass l y ≤ mass l x*mass l z := by
  induction l with
  | nil => rw [mass_nil,mass_nil,mass_nil]; grind
  | cons i l ih =>
    have hx' (j : H) (hj : j ∈ l) := hx j (List.mem_cons_of_mem _ hj)
    have hz' (j : H) (hj : j ∈ l) := hz j (List.mem_cons_of_mem _ hj)
    have h := ih hx' hz' (fun j hj => hy j (List.mem_cons_of_mem _ hj))
    have hi := hy i (by simp)
    have hh := cross_bound (hx i (by simp)) (hz i (by simp))
      (mass_nonneg l hx') (mass_nonneg l hz') hi h
    simp only [mass_cons]
    grind

theorem uniform (l : List H) {f : H → R} {K : R} (hp : 0 ≤ K)
    (h : ∀ i ∈ l, f i*f i ≤ K) :
    mass l f*mass l f ≤ cnt R l.length*(cnt R l.length*K) := by
  have hh := weighted (x := fun _ => (1:R)) (y := f) (z := fun _ => K) l
    (fun _ _ => by grind) (fun _ _ => hp) (fun i hi => by have := h i hi; grind)
  rw [mass_const,mass_const] at hh
  grind

theorem discounted {h feat err f w : Tag → R}
    (hc : Conserved h)
    (hf : ∀ a, 0 ≤ f a) (hr : Recurs f feat)
    (hw : ∀ a, 0 ≤ w a) (hscale : ∀ a, ∀ b ∈ children a, 4*w b=w a)
    (hstep : ∀ a, Nest root a →
      let z := err a-follow err a
      2*(z*z) ≤ w a*h a*feat a)
    (N : Nat) (hN : ∀ a, Nest root a → N ≤ a.2.length →
      err a*err a ≤ w a*h a*f a) :
    err root*err root ≤ w root*h root*f root := by
  suffices hs : ∀ (n : Nat) (a : Tag), Nest root a → N ≤ a.2.length+n →
      err a*err a ≤ w a*h a*f a from hs N root (Nest.refl root) (by omega)
  intro n
  induction n with
  | zero => intro a ha hn; exact hN a ha (by omega)
  | succ n ih =>
    intro a ha hn
    have hh (b : Tag) (hb : b ∈ children a) : (2*err b)*(2*err b) ≤ h b*(w a*f b) := by
      have hd := children_depth hb
      have h₁ := ih b (nest_trans ha (children_nest hb)) (by omega)
      rw [← hscale a b hb]
      grind
    have h₁ := weighted (children a) (x := h) (y := fun b => 2*err b)
      (z := fun b => w a*f b) (fun b _ => hc.1 b)
      (fun b _ => OrderedRing.mul_nonneg (hw a) (hf b)) hh
    rw [mass_mul,mass_mul,hc.2] at h₁
    have h₂ := hstep a ha
    have h₃ := sq_nonneg (err a-2*follow err a)
    have h₄ := congrArg (fun x => w a*h a*x) (hr a)
    have h₅ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (hw a) (hc.1 a))
      (mass_nonneg (children a) (fun b _ => hf b))
    unfold follow at h₂ h₃ h₄
    grind

noncomputable def size (p : Prepared v) (B : R) (a : Tag) := B*(tile p.J 0 a).side

theorem size_half (p : Prepared v) (B : R) {b : Tag} (hb : b ∈ children a) :
    2*size p B b=size p B a := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  unfold size
  rw [tile_extend]
  change 2*(B*((tile p.J 0 a).side/2))=_
  have := Field.div_mul_cancel (x := (tile p.J 0 a).side) (by grind : (2:R) ≠ 0)
  grind

theorem size_scale (p : Prepared v) (C B : R) (a : Tag) (b : Tag)
    (hb : b ∈ children a) :
    4*(C*size p B b*size p B b)=C*size p B a*size p B a := by
  rw [← size_half p B hb]
  grind

def covariance (l : List H) (F : H → H → R) :=
  mass l (fun u => F u u)-mass l (fun u => mean l (F u))

def drift (l r : List H) (F : H → H → R) (f : H → R) :=
  mass r fun u => mean r (fun v => F u v-f v)-mean l (fun v => F u v-f v)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem mean_sub (l : List H) (f g : H → R) :
    mean l (fun u => f u-g u)=mean l f-mean l g := by
  unfold mean
  rw [mass_sub]
  simp only [Field.div_eq_mul_inv]
  grind

theorem covariance_zero (l : List H) (F : H → H → R)
    (he : ∀ u ∈ l, ∀ v ∈ l, F u=F v) : covariance l F=0 := by
  cases l with
  | nil => rw [covariance,mass_nil,mass_nil]; grind
  | cons a l =>
    have h₁ : mass (a::l) (fun u => F u u)=mass (a::l) (F a) :=
      mass_congr _ (fun u hu => by rw [he u hu a (by simp)])
    have h₂ : mass (a::l) (fun u => mean (a::l) (F u))=mass (a::l) (fun _ => mean (a::l) (F a)) :=
      mass_congr _ (fun u hu => by rw [he u hu a (by simp)])
    rw [covariance,h₁,h₂,mass_const,expand_mean]
    grind

theorem drift_id (l r : List H) (F : H → H → R) (f : H → R) :
    drift l r F f=mass r (fun u => mean r (F u))-mass r f-
      (mass r (fun u => mean l (F u))-mass r (fun _ => mean l f)) := by
  unfold drift
  simp only [mean_sub,mass_sub]
  rw [mass_const r (mean r f),expand_mean]

theorem cov_split {l : List H} {cs : List U} {g : U → List H}
    (hs : (cs.flatMap g).Perm l) (F : H → H → R) (f : H → R) :
    covariance l F-mass cs (fun b => covariance (g b) F)=
      mass cs (fun b => drift l (g b) F f) := by
  have hp (k : H → R) : mass cs (fun b => mass (g b) k)=mass l k := by
    rw [← flat_mass,perm_mass hs]
  simp only [covariance,drift_id,mass_sub,hp]
  rw [mass_const,expand_mean]
  grind

noncomputable def reading (v : View V I R η A D d m₀) (ij : Role×Role)
    (K : R×R → R → R → R) (u : V×V) := observable η v.z v.X ij (K (v.pt u))

def Smooth (p : Prepared v) (root : Tag) (B : R) (K : R×R → R → R → R) :=
  ∀ a, Nest root a → ∀ u ∈ tileAtoms p a,
    Test (fun x y => K (v.pt u) x y-K (tile p.J 0 a).lo x y) (size p B a)

variable {i j : Role} {K : R×R → R → R → R} {B : R}

theorem tile_sub (p : Prepared v) (a : Tag) :
    tileAtoms p a ⊆ atoms v.input.s η v.z v.X :=
  fun _ hu => (mem_atTag.mp hu).1

theorem cov_step (hb : Before i j) (hB : 0 ≤ B) (hK : Smooth p root B K)
    (ha : Nest root a) :
    let err := fun b => covariance (tileAtoms p b) (reading v (i,j) K)
    let z := err a-follow err a
    2*(z*z) ≤ 18*size p B a*size p B a*counts p a*p.E a := by
  let r := size p B a
  let F := reading v (i,j) K
  let f := observable η v.z v.X (i,j) (K (tile p.J 0 a).lo)
  let T := tileAtoms p
  let J := fun b => jump (angular p.mesh η v.z) (T a) (T b)
  let y := fun b => drift (T a) (T b) F f
  have hr : 0 ≤ r := OrderedRing.mul_nonneg hB (by have := tile_pos p.gauge.pos 0 a; grind)
  have hc (b : Tag) : 0 ≤ 9*r*r*J b := OrderedRing.mul_nonneg
    (by have := sq_nonneg r; grind) (jump_nonneg _ _ _)
  have h₁ (b : Tag) (hd : b ∈ children a) :
      y b*y b ≤ counts p b*(9*r*r*(counts p b*J b)) := by
    have hv (u : V×V) (hu : u ∈ T b) :
        let val := fun t => F u t-f t
        (mean (T b) val-mean (T a) val)*(mean (T b) val-mean (T a) val) ≤ 9*r*r*J b := by
      have hu' : u ∈ T a :=
        (atTag_sublist p.J v.all v.pt (children_nest hd)).subset hu
      have hh := mean_test p.mesh η v.z hb (hK a ha u hu') hr (tile_sub p a) (tile_sub p b)
      have he : (fun t => F u t-f t) = observable η v.z v.X (i,j)
          (fun x y => K (v.pt u) x y-K (tile p.J 0 a).lo x y) := by
        funext t
        unfold F f reading observable mask
        simp only
        split <;> grind
      rw [he]
      exact hh
    have hh := uniform (T b) (f := fun u =>
      mean (T b) (fun t => F u t-f t)-mean (T a) (fun t => F u t-f t)) (hc b) hv
    change y b*y b ≤ counts p b*(counts p b*(9*r*r*J b)) at hh
    grind
  have hh := weighted (children a) (x := counts p) (y := y)
    (z := fun b => 9*r*r*(counts p b*J b)) (fun b _ => (counts_conserved p).1 b)
    (fun b _ => by
      have h := OrderedRing.mul_nonneg ((counts_conserved p).1 b) (hc b)
      grind) h₁
  rw [mass_mul,(counts_conserved p).2] at hh
  change mass (children a) y*mass (children a) y ≤ counts p a*(9*r*r*p.E a) at hh
  have hs := cov_split (g := T) (partition p.gauge.pos a v.all v.pt) F f
  change covariance (T a) F-mass (children a) (fun b => covariance (T b) F)=mass (children a) y at hs
  change 2*((covariance (T a) F-mass (children a) (fun b => covariance (T b) F))*
    (covariance (T a) F-mass (children a) (fun b => covariance (T b) F))) ≤
    18*r*r*counts p a*p.E a
  rw [hs]
  grind

theorem angular_bound (ha : Accumulates R)
    (hh : Futures (counts p) p.E (tileScore p) L G)
    (hb : Before i j) (hB : 0 ≤ B) (hK : Smooth p root B K) :
    let z := covariance (tileAtoms p root) (reading v (i,j) K)
    z*z ≤ 18*size p B root*size p B root*counts p root*G root := by
  obtain ⟨N,hN⟩ := CapSupport101.cutoff p.gauge.pos ha v.all v.pt
  let err := fun a => covariance (tileAtoms p a) (reading v (i,j) K)
  let w := fun a => 18*size p B a*size p B a
  have hpos (a : Tag) : 0 ≤ w a := by
    have := sq_nonneg (size p B a)
    unfold w
    grind
  apply discounted (err := err) (w := w) (counts_conserved p) (fun a => (hh.angBound a).1)
    hh.angRec hpos (size_scale p 18 B) (fun _ h => cov_step hb hB hK h) N
  intro a _ hn
  have he : err a=0 := covariance_zero _ _ (fun u hu t ht => by
    unfold reading
    rw [hN a hn u hu t ht])
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (hpos a) ((counts_conserved p).1 a))
    (hh.angBound a).1
  rw [he]
  grind

def Regular (p : Prepared v) (root : Tag) (B : R) (f : V×V → R) (avg : Tag → R) :=
  ∀ a, Nest root a →
    follow avg a=4*avg a ∧
    (∀ b ∈ children a, Box (size p B a) (avg b-avg a)) ∧
    (∀ u ∈ tileAtoms p a, Box (size p B a) (f u-avg a))

noncomputable def loc (p : Prepared v) (f : V×V → R) (avg : Tag → R) (a : Tag) :=
  mass (tileAtoms p a) f-counts p a*avg a

theorem box_sq {r t : R} (h : Box r t) : t*t ≤ r*r := by
  unfold Box at h
  have := OrderedRing.mul_nonneg (by grind : 0 ≤ r-t) (by grind : 0 ≤ r+t)
  grind

theorem loc_split (p : Prepared v) (f : V×V → R) {avg : Tag → R}
    (h : follow avg a=4*avg a) :
    4*(loc p f avg a-follow (loc p f avg) a) =
      mass (children a) (fun b => (4*counts p b-counts p a)*(avg b-avg a)) := by
  have hp := perm_mass (partition p.gauge.pos a v.all v.pt) f
  change mass ((children a).flatMap (tileAtoms p)) f=mass (tileAtoms p a) f at hp
  rw [flat_mass] at hp
  have he (b : Tag) : (4*counts p b-counts p a)*(avg b-avg a) =
      4*(counts p b*avg b)-4*avg a*counts p b-counts p a*avg b+counts p a*avg a := by grind
  unfold follow at h
  unfold loc follow
  rw [mass_congr (children a) (fun b _ => he b)]
  rw [mass_sub,hp,mass_add,mass_sub,mass_sub,mass_mul,mass_mul,mass_mul,mass_four,
      (counts_conserved p).2,h]
  grind

variable {f : V×V → R} {avg : Tag → R}

theorem loc_step (hh : Regular p root B f avg)
    (ha : Nest root a) :
    let z := loc p f avg a-follow (loc p f avg) a
    2*(z*z) ≤ 8*size p B a*size p B a*counts p a*swing (counts p) a := by
  obtain ⟨h₁,h₂,_⟩ := hh a ha
  let x := counts p a
  let r := size p B a
  let y := fun b => (4*counts p b-x)*(avg b-avg a)
  let z := fun b => stepCost x (counts p b)
  have he := loc_split p f h₁
  have hx : 0 ≤ x := (counts_conserved p).1 a
  change 4*(loc p f avg a-follow (loc p f avg) a) = mass (children a) y at he
  by_cases hx' : 0 < x
  · have hp (b : Tag) (hb : b ∈ children a) : y b*y b ≤ 16*x*r*r*z b := by
      have ht := OrderedRing.mul_le_mul_of_nonneg_left (box_sq (h₂ b hb)) (sq_nonneg (4*counts p b-x))
      change (4*counts p b-x)*(4*counts p b-x)*((avg b-avg a)*(avg b-avg a)) ≤
        (4*counts p b-x)*(4*counts p b-x)*(r*r) at ht
      rw [(step_pos hx' (counts p b)).2] at ht
      have hd := congrArg (fun u => u*((avg b-avg a)*(avg b-avg a))) (step_pos hx' (counts p b)).2
      unfold y z
      grind
    have hw := weighted (children a) (x := fun _ => 16*x*r*r) (y := y) (z := z)
      (fun _ _ => by have := OrderedRing.mul_nonneg hx (sq_nonneg r); grind)
      (fun b _ => (step_pos hx' (counts p b)).1) hp
    rw [mass_four,← he] at hw
    change 2*((loc p f avg a-follow (loc p f avg) a)*(loc p f avg a-follow (loc p f avg) a)) ≤
      8*r*r*x*mass (children a) z
    grind
  · have he' : x=0 := by grind
    have hp (b : Tag) (hb : b ∈ children a) : y b=0 := by
      have hl := (counts_conserved p).1 b
      have hu : counts p b ≤ x := (counts_conserved p).down hb
      unfold y
      have hh' : counts p b=0 := by grind
      rw [hh',he']
      grind
    rw [mass_congr _ hp,mass_zero] at he
    change counts p a=0 at he'
    have hz : loc p f avg a-follow (loc p f avg) a=0 := by grind
    rw [he',hz]
    grind

theorem position_bound (ha : Accumulates R)
    (hh : Futures (counts p) p.E (tileScore p) L G)
    (hf : Regular p root B f avg) :
    let z := loc p f avg root
    z*z ≤ 8*size p B root*size p B root*counts p root*L root := by
  obtain ⟨N,hN⟩ := CapSupport101.cutoff p.gauge.pos ha v.all v.pt
  let w := fun a => 8*size p B a*size p B a
  have hpos (a : Tag) : 0 ≤ w a := by
    have := sq_nonneg (size p B a)
    unfold w
    grind
  apply discounted (err := loc p f avg) (w := w) (counts_conserved p) (fun a => (hh.posBound a).1)
    hh.posRec hpos (size_scale p 8 B) (fun _ h => loc_step hf h) N
  intro a h hn
  have hm := uniform (tileAtoms p a) (f := fun u => f u-avg a) (sq_nonneg (size p B a))
    (fun u hu => box_sq ((hf a h).2.2 u hu))
  rw [mass_sub,mass_const] at hm
  change loc p f avg a*loc p f avg a ≤
    counts p a*(counts p a*(size p B a*size p B a)) at hm
  by_cases hx : 0 < counts p a
  · have hp : 0 < (tileAtoms p a).length := by
      apply Classical.byContradiction
      intro hn
      have he : p.H a=0 := by change (tileAtoms p a).length=0; omega
      rw [counts,he,cnt_zero] at hx
      grind
    obtain ⟨b,hb,he,_⟩ := single_active hp (hN a hn)
    have hv : counts p b=counts p a := congrArg (fun l => cnt R (List.length l)) he
    have hs := swing_full (counts_conserved p) hx hb hv
    have hr := hh.posRec a
    have hl : 0 ≤ follow L a := mass_nonneg _ (fun c _ => (hh.posBound c).1)
    have hq := OrderedRing.mul_le_mul_of_nonneg_left (by grind : counts p a ≤ 8*L a)
      (OrderedRing.mul_nonneg ((counts_conserved p).1 a) (sq_nonneg (size p B a)))
    unfold w
    grind
  · have hv := (counts_conserved p).1 a
    have hx' : counts p a=0 := by grind
    rw [hx'] at hm ⊢
    grind

end CapTest101

#print axioms CapTest101.weighted
#print axioms CapTest101.discounted
#print axioms CapTest101.cov_split
#print axioms CapTest101.cov_step
#print axioms CapTest101.angular_bound
#print axioms CapTest101.loc_split
#print axioms CapTest101.loc_step
#print axioms CapTest101.position_bound
