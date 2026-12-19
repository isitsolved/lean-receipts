import CapPairs101

/-!
# Finite cumulative angular coordinates

Use actual ordered slopes, allowing repetitions. The terminal gap
(1,2) has weight one. Every test on the finite angular product exactly
decomposes by two telescopings. The dual estimate is finite and costs no
log of the mesh size or separation between slopes.
-/
namespace CapCDF101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101

variable {V R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {s : List V} {X : V → R}

abbrev Arc (R : Type) := R×R
abbrev Rectangle (R : Type) := Arc R × Arc R

def links (x : R) : List R → List (Arc R)
  | [] => [(x,2)]
  | y::ys => (x,y)::links y ys

def gap (e : Arc R) := e.2-e.1
def delta (f : R → R) (e : Arc R) := f e.1-f e.2

noncomputable def flag (p : Prop) : R := mask p 1

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem telescope (f : R → R) (x : R) (ys : List R) :
    mass (links x ys) (delta f)=f x-f 2 := by
  induction ys generalizing x with
  | nil => rw [links,mass_cons,mass_nil]; unfold delta; grind
  | cons y ys ih =>
    rw [links,mass_cons,ih]
    unfold delta
    grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem sum_gaps (x : R) (ys : List R) : mass (links x ys) gap=2-x := by
  induction ys generalizing x with
  | nil => rw [links,mass_cons,mass_nil]; unfold gap; grind
  | cons y ys ih => rw [links,mass_cons,ih]; unfold gap; grind

theorem link_bounds {x : R} {ys : List R}
    (h : (x::ys).Pairwise (· ≤ ·)) (hb : ∀ y ∈ x::ys, Box 1 y) :
    ∀ e ∈ links x ys, 0 ≤ gap e ∧ Box 1 e.1 ∧ (Box 1 e.2 ∨ e.2=2) := by
  induction ys generalizing x with
  | nil =>
    have hx := hb x List.mem_cons_self
    simp only [links,List.forall_mem_singleton]
    unfold gap Box at *
    grind
  | cons y ys ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    obtain ⟨h₃,h₄⟩ := List.forall_mem_cons.mp hb
    rw [links,List.forall_mem_cons]
    have := h₁ y List.mem_cons_self
    exact ⟨⟨by unfold gap; grind,h₃,.inl (h₄ y List.mem_cons_self)⟩,ih h₂ h₄⟩

theorem at_head {x : R} {ys : List R} (h : (x::ys).Pairwise (· ≤ ·))
    (f : R → R) (hf : f 2=0) :
    mass (links x ys) (fun e => flag (x ≤ e.1)*delta f e)=f x := by
  have le (a : R) (l : List R) : ∀ e ∈ links a l, e.1 ∈ a::l := by
    induction l generalizing a with
    | nil => simp [links]
    | cons b l ih =>
      rw [links,List.forall_mem_cons]
      exact ⟨List.mem_cons_self,fun e he => List.mem_cons_of_mem _ (ih b e he)⟩
  have he : ∀ e ∈ links x ys, flag (x ≤ e.1)*delta f e=delta f e := by
    intro e he
    have h₁ : x ≤ e.1 := by
      rcases List.mem_cons.mp (le x ys e he) with h' | h'
      · grind
      · exact (List.pairwise_cons.mp h).1 _ h'
    rw [flag,mask_true h₁]
    grind
  rw [mass_congr _ he,telescope,hf]
  grind

theorem at_value {x t : R} {ys : List R} (h : (x::ys).Pairwise (· ≤ ·))
    (ht : t ∈ x::ys) (f : R → R) (hf : f 2=0) :
    mass (links x ys) (fun e => flag (t ≤ e.1)*delta f e)=f t := by
  induction ys generalizing x with
  | nil =>
    have he : t=x := by simpa using ht
    rw [he]
    exact at_head h f hf
  | cons y ys ih =>
    by_cases he : t=x
    · rw [he]
      exact at_head h f hf
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    have h₃ := (List.mem_cons.mp ht).resolve_left he
    have h₄ := h₁ t h₃
    rw [links,mass_cons,ih h₂ h₃,flag,mask_false (by simp only; grind : ¬t ≤ (x,y).1)]
    grind

def weight (p : Rectangle R) := gap p.1*gap p.2
def coeff (f : R → R → R) (p : Rectangle R) :=
  f p.1.1 p.2.1-f p.1.2 p.2.1-(f p.1.1 p.2.2-f p.1.2 p.2.2)
noncomputable def below (u v : R) (p : Rectangle R) :=
  (flag (u ≤ p.1.1) : R)*flag (v ≤ p.2.1)

structure Mesh (s : List V) (X : V → R) (A : List (Arc R)) : Prop where
  total : mass A gap=3
  terminal : ((1:R),2) ∈ A
  bounds : ∀ e ∈ A, 0 ≤ gap e ∧ Box 1 e.1 ∧ (Box 1 e.2 ∨ e.2=2)
  repr : ∀ a ∈ s, Box 1 (X a) → ∀ f : R → R, f 2=0 →
    mass A (fun e => flag (X a ≤ e.1)*delta f e)=f (X a)

theorem mesh (s : List V) (X : V → R) : ∃ A : List (Arc R), Mesh s X A := by
  classical
  let le := fun a b : R => decide (a ≤ b)
  let Ys := (choose s (fun a => Box 1 (X a))).map X
  let ys := Ys.mergeSort le
  have hm : ∀ u ∈ ys, Box 1 u := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hu)
    exact ((mem_choose s (fun a => Box 1 (X a))).mp ha).2
  have ho : ys.Pairwise (· ≤ ·) := by
    have ht : ∀ a b c, le a b=true → le b c=true → le a c=true := by simp [le]; grind
    have h₁ : ∀ a b, (le a b || le b a)=true := by simp [le]; grind
    exact (List.pairwise_mergeSort ht h₁ Ys).imp (fun h => by simpa [le] using h)
  have h₁ : (ys++[1]).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨ho,by simp,?_⟩
    intro u hu v hv
    simp only [List.mem_singleton] at hv
    rw [hv]
    exact (hm u hu).2
  have hb : ∀ u ∈ ys++[1], Box 1 u := by
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact hm u h
    · simp only [List.mem_singleton] at h
      unfold Box
      grind
  have hr : ((-1:R)::(ys++[1])).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨fun u hu => (hb u hu).1,h₁⟩
  have ht (x : R) (l : List R) : ((1:R),2) ∈ links x (l++[1]) := by
    induction l generalizing x with
    | nil => simp [links]
    | cons y l ih =>
      rw [List.cons_append,links]
      exact List.mem_cons_of_mem _ (ih y)
  refine ⟨links (-1) (ys++[1]),⟨by rw [sum_gaps]; grind,ht _ _,
    link_bounds hr (List.forall_mem_cons.mpr ⟨by unfold Box; grind,hb⟩),?_⟩⟩
  intro a ha hbox f hf
  have hv : X a ∈ ys := List.mem_mergeSort.mpr (List.mem_map.mpr
    ⟨a,(mem_choose s _).mpr ⟨ha,hbox⟩,rfl⟩)
  exact at_value hr (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl hv))) f hf

variable {A : List (Arc R)}

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Mesh.sum (h : Mesh s X A) : mass (cart A A) weight=9 := by
  rw [mass_cart]
  have he (y : Arc R) : mass A (fun x => weight (x,y))=3*gap y := by
    change mass A (fun x => gap x*gap y)=3*gap y
    rw [mass_mul_right,h.total]
  rw [mass_congr _ (fun y _ => he y),mass_mul,h.total]
  grind

theorem Mesh.positive (h : Mesh s X A) {p : Rectangle R} (hp : p ∈ cart A A) :
    0 ≤ weight p := by
  obtain ⟨ha,hb⟩ := cart_members hp
  exact OrderedRing.mul_nonneg (h.bounds _ ha).1 (h.bounds _ hb).1

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Mesh.represent (h : Mesh s X A) {a b : V} (ha : a ∈ s) (hb : b ∈ s)
    (ha' : Box 1 (X a)) (hb' : Box 1 (X b)) (f : R → R → R)
    (hx : ∀ y, f 2 y=0) (hy : ∀ x, f x 2=0) :
    mass (cart A A) (fun p => below (X a) (X b) p*coeff f p)=f (X a) (X b) := by
  rw [mass_cart]
  have he (y : Arc R) : mass A (fun x => below (X a) (X b) (x,y)*coeff f (x,y))=
      flag (X b ≤ y.1)*delta (f (X a)) y := by
    let g := fun u => f u y.1-f u y.2
    have hg : g 2=0 := by unfold g; rw [hx,hx]; grind
    have h₁ := h.repr a ha ha' g hg
    have he' (x : Arc R) : below (X a) (X b) (x,y)*coeff f (x,y)=
        flag (X b ≤ y.1)*(flag (X a ≤ x.1)*delta g x) := by
      unfold below coeff delta g
      grind
    rw [mass_congr _ (fun x _ => he' x),mass_mul,h₁]
    rfl
  rw [mass_congr _ (fun y _ => he y)]
  exact h.repr b hb hb' _ (hy _)

theorem dual_point {w B c : R} (hw : 0 ≤ w) (hc : Box (B*w) c) (a t : R) :
    18*t*c*a ≤ w*(t*t) + 81*B*B*(w*(a*a)) := by
  unfold Box at hc
  by_cases h : 0 ≤ t*a
  · have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hc.2 h
    have h₂ := OrderedRing.mul_nonneg hw (sq_nonneg (t-9*B*a))
    grind
  · have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hc.1 (by grind : 0 ≤ -(t*a))
    have h₂ := OrderedRing.mul_nonneg hw (sq_nonneg (t+9*B*a))
    grind

def energy (A : List (Arc R)) (g : Rectangle R → R) :=
  mass (cart A A) (fun p => weight p*(g p*g p))

def pair (A : List (Arc R)) (f : R → R → R) (g : Rectangle R → R) :=
  mass (cart A A) (fun p => g p*coeff f p)

theorem Mesh.dual (h : Mesh s X A)
    (f : R → R → R) (g : Rectangle R → R) {B : R}
    (hc : ∀ p ∈ cart A A, Box (B*weight p) (coeff f p)) :
    pair A f g*pair A f g ≤ 9*B*B*energy A g := by
  let t := pair A f g
  have he (p : Rectangle R) (hp : p ∈ cart A A) :
      18*t*(g p*coeff f p) ≤ weight p*(t*t) + 81*B*B*(weight p*(g p*g p)) := by
    have := dual_point (h.positive hp) (hc p hp) (g p) t
    grind
  have h₁ := mass_le _ he
  rw [mass_mul,mass_add,mass_mul_right,mass_mul,h.sum] at h₁
  change 18*t*t ≤ 9*(t*t)+81*B*B*energy A g at h₁
  change t*t ≤ _
  grind

/-- The four finite-difference bounds are stated directly. In the real
application they follow from the value, first and mixed derivatives
on the slope rectangle with a zero extension at the terminal point 2. -/
structure Test (f : R → R → R) (B : R) : Prop where
  endX : ∀ y, f 2 y=0
  endY : ∀ x, f x 2=0
  size : ∀ x y, Box 1 x → Box 1 y → Box B (f x y)
  dx : ∀ x x' y, Box 1 x → Box 1 x' → Box 1 y → x ≤ x' →
    Box (B*(x'-x)) (f x y-f x' y)
  dy : ∀ x y y', Box 1 x → Box 1 y → Box 1 y' → y ≤ y' →
    Box (B*(y'-y)) (f x y-f x y')
  mixed : ∀ x x' y y', Box 1 x → Box 1 x' → Box 1 y → Box 1 y' → x ≤ x' → y ≤ y' →
    Box (B*((x'-x)*(y'-y))) (f x y-f x' y-(f x y'-f x' y'))

theorem Mesh.test_bound (h : Mesh s X A) {f : R → R → R} {B : R} (hf : Test f B) (hB : 0 ≤ B)
    (p : Rectangle R) (hp : p ∈ cart A A) : Box (B*weight p) (coeff f p) := by
  obtain ⟨ha,hb⟩ := cart_members hp
  obtain ⟨hx,hx₁,hx₂⟩ := h.bounds _ ha
  obtain ⟨hy,hy₁,hy₂⟩ := h.bounds _ hb
  unfold gap at hx hy
  have h₁ : p.1.1 ≤ p.1.2 := by grind
  have h₂ : p.2.1 ≤ p.2.2 := by grind
  unfold weight coeff gap
  rcases hx₂ with hx' | hx' <;> rcases hy₂ with hy' | hy'
  · exact hf.mixed _ _ _ _ hx₁ hx' hy₁ hy' h₁ h₂
  · have hs := hf.dx _ _ _ hx₁ hx' hy₁ h₁
    have hz := OrderedRing.mul_le_mul_of_nonneg_left (by unfold Box at hy₁;grind : 1 ≤ p.2.2-p.2.1)
      (OrderedRing.mul_nonneg hB hx)
    rw [hy'] at hz
    rw [hy',hf.endY,hf.endY]
    unfold Box at *
    grind
  · have hs := hf.dy _ _ _ hx₁ hy₁ hy' h₂
    have hz := OrderedRing.mul_le_mul_of_nonneg_left (by unfold Box at hx₁;grind : 1 ≤ p.1.2-p.1.1)
      (OrderedRing.mul_nonneg hB hy)
    rw [hx'] at hz
    rw [hx',hf.endX,hf.endX]
    unfold Box at *
    grind
  · have hs := hf.size _ _ hx₁ hy₁
    have hz : 1 ≤ (p.1.2-p.1.1)*(p.2.2-p.2.1) := by
      have := mul_le (by grind : (0:R) ≤ 1) (by grind : (0:R) ≤ 1)
        (by unfold Box at hx₁; grind : 1 ≤ p.1.2-p.1.1)
        (by unfold Box at hy₁; grind : 1 ≤ p.2.2-p.2.1)
      grind
    rw [hx',hy'] at hz
    have := OrderedRing.mul_le_mul_of_nonneg_left hz hB
    rw [hx',hy',hf.endY,hf.endY,hf.endX]
    unfold Box at *
    grind

variable {η : R} {z : Quad R}

def families : List (Role×Role) :=
  [(.A,.B),(.A,.C),(.A,.D),(.B,.C),(.B,.D),(.C,.D)]

theorem family_mem (i j : Role) : (i,j) ∈ families ↔ Before i j := by
  cases i <;> cases j <;> simp [families,Before]

noncomputable def signal (η : R) (z : Quad R) (X : V → R) (ij : Role×Role)
    (p : Rectangle R) (u : V×V) :=
  mask (Family η z X ij.1 ij.2 u) (below (X u.1) (X u.2) p)

noncomputable def observable (η : R) (z : Quad R) (X : V → R) (ij : Role×Role)
    (f : R → R → R) (u : V×V) := mask (Family η z X ij.1 ij.2 u) (f (X u.1) (X u.2))

theorem signal_bit (η : R) (z : Quad R) (X : V → R) (ij : Role×Role)
    (p : Rectangle R) (u : V×V) : signal η z X ij p u=0 ∨ signal η z X ij p u=1 := by
  unfold signal below flag mask
  grind

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem terminal (η : R) (z : Quad R) (X : V → R) (ij : Role×Role) (u : V×V) :
    signal η z X ij ((1,2),(1,2)) u=flag (Family η z X ij.1 ij.2 u) := by
  unfold signal below flag
  by_cases h : Family η z X ij.1 ij.2 u
  · have h₁ := h.1.1.2
    have h₂ := h.2.1.2
    rw [mask_true h,mask_true h]
    simp only [mask_true h₁,mask_true h₂]
    grind
  · rw [mask_false h,mask_false h]

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Mesh.exact_signal (h : Mesh s X A) (η : R) (z : Quad R) (ij : Role×Role)
    {f : R → R → R} {B : R} (hf : Test f B) (u : V×V) (hu : u ∈ atoms s η z X) :
    mass (cart A A) (fun p => signal η z X ij p u*coeff f p)=observable η z X ij f u := by
  obtain ⟨ha,hb,_⟩ := atoms_mem.mp hu
  by_cases hh : Family η z X ij.1 ij.2 u
  · simp only [signal,observable,mask_true hh]
    exact h.represent ha hb hh.1.1 hh.2.1 f hf.endX hf.endY
  · simp only [signal,observable,mask_false hh]
    exact (mass_congr _ (g := fun _ => (0:R)) (fun _ _ => by grind)).trans (mass_zero _)

noncomputable def cdf (η : R) (z : Quad R) (X : V → R) (ij : Role×Role)
    (l : List (V×V)) (a : V×V → R) (p : Rectangle R) :=
  mass l (fun u => a u*signal η z X ij p u)

theorem Mesh.pairing (h : Mesh s X A) (η : R) (z : Quad R) (ij : Role×Role)
    {f : R → R → R} {B : R} (hf : Test f B) (hB : 0 ≤ B)
    {l : List (V×V)} (hl : l ⊆ atoms s η z X) (a : V×V → R) :
    let val := mass l (fun u => a u*observable η z X ij f u)
    val*val ≤ 9*B*B*energy A (cdf η z X ij l a) := by
  have he : pair A f (cdf η z X ij l a) = mass l (fun u => a u*observable η z X ij f u) := by
    unfold pair cdf
    simp only [← mass_mul_right]
    rw [swap_mass]
    apply mass_congr
    intro u hu
    rw [← h.exact_signal η z ij hf u (hl hu),← mass_mul]
    exact mass_congr _ (fun _ _ => by grind)
  have hs := h.dual f (cdf η z X ij l a) (h.test_bound hf hB)
  rw [he] at hs
  exact hs

abbrev Index (R : Type) := (Role×Role) × Rectangle R

def codes (A : List (Arc R)) : List (Index R) :=
  families.flatMap fun ij => (cart A A).map fun p => (ij,p)

def wgt (t : Index R) := weight t.2

noncomputable def sensor (η : R) (z : Quad R) (X : V → R) (t : Index R) (u : V×V) :=
  signal η z X t.1 t.2 u

omit [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem codes_mem (t : Index R) : t ∈ codes A ↔ Before t.1.1 t.1.2 ∧ t.2 ∈ cart A A := by
  constructor
  · intro ht
    obtain ⟨ij,hij,hp⟩ := List.mem_flatMap.mp ht
    obtain ⟨p,hp',he⟩ := List.mem_map.mp hp
    cases he
    exact ⟨(family_mem _ _).mp hij,hp'⟩
  · rintro ⟨hij,hp⟩
    exact List.mem_flatMap.mpr ⟨t.1,(family_mem _ _).mpr hij,List.mem_map.mpr ⟨t.2,hp,rfl⟩⟩

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem codes_mass (A : List (Arc R)) (f : Index R → R) :
    mass (codes A) f = mass families (fun ij => mass (cart A A) (fun p => f (ij,p))) := by
  unfold codes
  generalize families=l
  induction l with
  | nil => rw [List.flatMap_nil,mass_nil,mass_nil]
  | cons ij l ih =>
    rw [List.flatMap_cons,mass_append,mass_cons,ih]
    simp only [mass,List.map_map,Function.comp_def]

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Mesh.budget (h : Mesh s X A) : mass (codes A) wgt=54 := by
  rw [codes_mass]
  have he (ij : Role×Role) : mass (cart A A) (fun p => wgt (ij,p))=9 := h.sum
  rw [mass_congr _ (fun ij _ => he ij)]
  simp only [families,mass_cons,mass_nil]
  grind

theorem Mesh.wgt_pos (h : Mesh s X A) : ∀ t ∈ codes A, 0 ≤ wgt t :=
  fun t ht => h.positive ((codes_mem t).mp ht).2

end CapCDF101

#print axioms CapCDF101.at_value
#print axioms CapCDF101.mesh
#print axioms CapCDF101.Mesh.sum
#print axioms CapCDF101.Mesh.represent
#print axioms CapCDF101.Mesh.dual
#print axioms CapCDF101.Mesh.test_bound
#print axioms CapCDF101.signal_bit
#print axioms CapCDF101.terminal
#print axioms CapCDF101.Mesh.exact_signal
#print axioms CapCDF101.Mesh.pairing
#print axioms CapCDF101.codes_mass
#print axioms CapCDF101.Mesh.budget
#print axioms CapCDF101.Mesh.wgt_pos
