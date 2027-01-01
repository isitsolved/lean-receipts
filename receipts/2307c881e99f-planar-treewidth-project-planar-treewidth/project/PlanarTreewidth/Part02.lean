import PlanarTreewidth.Part01

/-!
# Weighted prices and substitution
-/

set_option linter.unusedSectionVars false

-- Planar.SweepIncidence
section
/-!
# Integer incidence labels

Each demand index has its own support and refined weight. In particular
parallel edges and repeated faces retain separate labels. Values away
from the support play no role.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*}

def osc (D : Finset α) (f : α → ℤ) : ℤ :=
  if h : D.Nonempty then
    (D.image f).max' (h.image f) - (D.image f).min' (h.image f)
  else 0

def ind [DecidableEq α] (X : Finset α) (x : α) : ℤ := Demand.bit (x ∈ X)

def lift (z : α → ℤ) : ι → α → ℤ := fun _ => z

def phi [Fintype ι] (d : ι → Finset α) (w : ι → Refined) (v : ι → α → ℤ) : Refined :=
  ∑ i, osc (d i) (v i) • w i

def Equivalent (d : ι → Finset α) (v u : ι → α → ℤ) :=
  ∀ i, ∀ x ∈ d i, ∀ y ∈ d i, v i x - v i y = u i x - u i y

def Protected (P : Finset α) (z : α → ℤ) := ∀ x ∈ P, z x = 0

structure Minimum [Fintype ι] (d : ι → Finset α) (w : ι → Refined)
    (v : ι → α → ℤ) (P : Finset α) (z : α → ℤ) : Prop where
  fixed : Protected P z
  le : ∀ u, Protected P u → phi d w (v + lift z) ≤ phi d w (v + lift u)

variable {D : Finset α} {x y : α} {f g : α → ℤ}

@[simp] theorem osc_empty (f : α → ℤ) : osc ∅ f = 0 := by simp [osc]

theorem sub_le_osc (hx : x ∈ D) (hy : y ∈ D) (f : α → ℤ) : f x - f y ≤ osc D f := by
  have hn : D.Nonempty := ⟨x,hx⟩
  rw [osc,dif_pos hn]
  exact sub_le_sub (le_max' _ _ (mem_image_of_mem f hx)) (min'_le _ _ (mem_image_of_mem f hy))

theorem osc_eq_sub (h : D.Nonempty) (f : α → ℤ) :
    ∃ x ∈ D, ∃ y ∈ D, osc D f = f x - f y := by
  obtain ⟨x,hx,he⟩ := mem_image.mp (max'_mem (D.image f) (h.image f))
  obtain ⟨y,hy,hg⟩ := mem_image.mp (min'_mem (D.image f) (h.image f))
  exact ⟨x,hx,y,hy,by rw [osc,dif_pos h,he,hg]⟩

theorem osc_le {r : ℤ} (hr : 0 ≤ r) (h : ∀ x ∈ D, ∀ y ∈ D, f x - f y ≤ r) :
    osc D f ≤ r := by
  rcases D.eq_empty_or_nonempty with rfl | hn
  · rwa [osc_empty]
  obtain ⟨x,hx,y,hy,he⟩ := osc_eq_sub hn f
  exact he.trans_le (h x hx y hy)

theorem osc_nonneg (D : Finset α) (f : α → ℤ) : 0 ≤ osc D f := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · rw [osc_empty]
  simpa only [sub_self] using sub_le_osc hx hx f

theorem osc_congr (h : ∀ x ∈ D, ∀ y ∈ D, f x - f y = g x - g y) : osc D f = osc D g :=
  le_antisymm (osc_le (osc_nonneg ..) fun x hx y hy =>
    (h x hx y hy).trans_le (sub_le_osc hx hy _))
    (osc_le (osc_nonneg ..) fun x hx y hy =>
      (h x hx y hy).symm.trans_le (sub_le_osc hx hy _))

theorem Equivalent.phi_eq [Fintype ι] {d : ι → Finset α} {v u : ι → α → ℤ}
    (h : Equivalent d v u) (w : ι → Refined) : phi d w v = phi d w u := by
  unfold phi
  exact sum_congr rfl fun i _ => congrArg (· • w i) (osc_congr (h i))

end Planar.Sweep.Incidence
end

-- Planar.TreeLocalPrice
section
/-!
# Local step prices

The input contains one charge per incidence index. Mixed charges may
already have arguments replaced by a seed. Slot charges pay for
touching the first slot and earn a credit for completing the second.
The optional common credit is one more slot with a refined weight.
-/

namespace Planar.Sweep.Local

open Finset Demand
variable {α ι : Type*} [DecidableEq α] {X Y : Finset α}

inductive Atom (α : Type*) where
  | mixed (D : Finset α)
  | slots (H K : Finset α)

namespace Atom

def charge (a : Atom α) (X Y : Finset α) : ℤ :=
  match a with
  | .mixed D => fee D X Y
  | .slots H K => Full.hit H Y + Held.miss K X - Held.miss K ∅

lemma slots_charge (H K X Y : Finset α) :
    (slots H K).charge X Y = Full.hit H Y - bit (K.Nonempty ∧ K ⊆ X) := by
  by_cases h : K = ∅
  · simp [charge,h,Held.miss,bit]
  have h₁ := Finset.nonempty_iff_ne_empty.mpr h
  have h₂ : ¬ K ⊆ ∅ := by simpa
  rw [charge,Held.miss_one h₂]
  by_cases hx : K ⊆ X
  · rw [Held.miss_zero hx]; simp [bit,h₁,hx]
  · rw [Held.miss_one hx]; simp [bit,hx]

lemma seed_charge (v : α) (X Y : Finset α) :
    (slots ∅ {v}).charge X Y = -bit (v ∈ X) := by
  simp [slots_charge,Full.hit,bit]

lemma zero (a : Atom α) : a.charge ∅ ∅ = 0 := by
  cases a with
  | mixed D => exact Held.fee_disjoint (by simp) (by simp)
  | slots H K => simp [charge,Full.hit,bit]

lemma meet (a : Atom α) (h : X ⊆ Y) (Z : Finset α) :
    a.charge (X ∩ Z) (Y ∩ Z) + a.charge (Y ∪ Z) (Y ∪ Z) ≤
      a.charge X Y + a.charge Z Z := by
  cases a with
  | mixed D => exact fee_meet D h Z
  | slots H K =>
    simp only [charge]
    have := Held.miss_meet K h Z
    have := Full.hit_submod H Y Z
    omega

lemma join [Fintype α] (a : Atom α) (h : X ⊆ Y) (Z : Finset α) :
    a.charge (X ∪ Z) (Y ∪ Z) + a.charge (X ∩ Z) (X ∩ Z) ≤
      a.charge X Y + a.charge Z Z := by
  cases a with
  | mixed D => exact fee_join D h Z
  | slots H K =>
    simp only [charge]
    have := Held.miss_join K X Z
    have := Full.hit_submod H Y Z
    have := Full.hit_mono H (show X ∩ Z ⊆ Y ∩ Z from inter_subset_inter_right h)
    omega

end Atom

variable [Fintype ι] {w : ι → Refined} {p : Finset α → Prop}
    {f g f' g' : ι → ℤ}

def total (w : ι → Refined) (f : ι → ℤ) := ∑ i, f i • w i

lemma total_add (w : ι → Refined) (f g : ι → ℤ) :
    total w (fun i => f i + g i) = total w f + total w g := by
  simp only [total,add_zsmul,sum_add_distrib]

lemma total_mono (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    total w f ≤ total w g :=
  sum_le_sum (fun i _ => zsmul_le_zsmul_left (hw i) (h i))

lemma total_eq (h : ∀ i, f i = g i) : total w f = total w g :=
  congrArg _ (funext h)

lemma total_pair (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i + g i ≤ f' i + g' i) :
    total w f + total w g ≤ total w f' + total w g' := by
  rw [← total_add,← total_add]
  exact total_mono hw h

structure Price (α ι : Type*) where
  atom : ι → Atom α
  seed : α
  credit : Refined

namespace Price

def model (a : Price α ι) (w : ι → Refined) (p : Finset α → Prop) : Model α Refined where
  permit := p
  step X Y := total w (fun i => (a.atom i).charge X Y) +
    (Atom.slots ∅ {a.seed}).charge X Y • a.credit

lemma step (a : Price α ι) (w : ι → Refined) (p : Finset α → Prop) (X Y : Finset α) :
    (a.model w p).step X Y = total w (fun i => (a.atom i).charge X Y) -
      (if a.seed ∈ X then a.credit else 0) := by
  by_cases h : a.seed ∈ X <;> simp [model,Atom.seed_charge,bit,h,sub_eq_add_neg]

lemma zero (a : Price α ι) (w : ι → Refined) (p : Finset α → Prop) :
    (a.model w p).price ∅ = 0 := by
  simp [Model.price,step,total,Atom.zero]

lemma laws [Fintype α] (a : Price α ι) (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a.credit)
    (hp : ∀ ⦃B C⦄, B ⊆ C → p C → p B) : (a.model w p).Laws := by
  refine ⟨hp, ?_, ?_⟩
  · intro X Y h Z
    simp only [model,Model.price]
    rw [add_add_add_comm, add_add_add_comm (total _ (fun i => (a.atom i).charge X Y))]
    refine add_le_add (total_pair hw (fun i => (a.atom i).meet h Z)) ?_
    rw [← add_zsmul,← add_zsmul]
    exact zsmul_le_zsmul_left ha ((Atom.slots ∅ {a.seed}).meet h Z)
  · intro X Y h Z
    simp only [model,Model.price]
    rw [add_add_add_comm, add_add_add_comm (total _ (fun i => (a.atom i).charge X Y))]
    refine add_le_add (total_pair hw (fun i => (a.atom i).join h Z)) ?_
    rw [← add_zsmul,← add_zsmul]
    exact zsmul_le_zsmul_left ha ((Atom.slots ∅ {a.seed}).join h Z)

end Price

end Planar.Sweep.Local
end

-- Planar.TreeLocalColors
section
/-!
# True colors and the local charging rule

The old and remaining parts of the near shore are P and R. The far
shore O consists of the distinguished movement G (empty in the full
case) and the residual T. J is the central shore.
-/

namespace Planar.Sweep.Local

open Finset Demand
variable {α : Type*} [DecidableEq α]

structure Colors (α : Type*) [DecidableEq α] where
  P : Finset α
  R : Finset α
  J : Finset α
  G : Finset α
  T : Finset α
  pr : Disjoint P R
  uj : Disjoint (P ∪ R) J
  ujo : Disjoint (P ∪ R ∪ J) (G ∪ T)
  gt : Disjoint G T
  cover : ∀ x, x ∈ P ∪ R ∪ J ∪ (G ∪ T)

def replace (v : α) (S D : Finset α) := D.image (fun x => if x ∈ S then v else x)

lemma replace_disjoint {S D : Finset α} (v : α) (h : Disjoint D S) :
    replace v S D = D := by
  apply Finset.image_congr (g := id)
    (fun x hx => if_neg (disjoint_left.mp h hx)) |>.trans
  exact image_id

namespace Colors

variable (c : Colors α) {D A X : Finset α}

def U := c.P ∪ c.R
def O := c.G ∪ c.T
def L := c.R ∪ c.J

lemma pj : Disjoint c.P c.J := (disjoint_union_left.mp c.uj).1
lemma rj : Disjoint c.R c.J := (disjoint_union_left.mp c.uj).2
lemma uo : Disjoint c.U c.O := (disjoint_union_left.mp c.ujo).1
lemma jo : Disjoint c.J c.O := (disjoint_union_left.mp c.ujo).2
lemma po : Disjoint c.P c.O := (disjoint_union_left.mp c.uo).1
lemma ro : Disjoint c.R c.O := (disjoint_union_left.mp c.uo).2
lemma pg : Disjoint c.P c.G := (disjoint_union_right.mp c.po).1
lemma pt : Disjoint c.P c.T := (disjoint_union_right.mp c.po).2
lemma ug : Disjoint c.U c.G := (disjoint_union_right.mp c.uo).1
lemma ut : Disjoint c.U c.T := (disjoint_union_right.mp c.uo).2
lemma pl : Disjoint c.P c.L := disjoint_union_right.mpr ⟨c.pr,c.pj⟩
lemma lo : Disjoint c.L c.O := disjoint_union_left.mpr ⟨c.ro,c.jo⟩
lemma lg : Disjoint c.L c.G := (disjoint_union_right.mp c.lo).1
lemma lt : Disjoint c.L c.T := (disjoint_union_right.mp c.lo).2

lemma colors (x : α) : x ∈ c.P ∨ x ∈ c.R ∨ x ∈ c.J ∨ x ∈ c.G ∨ x ∈ c.T := by
  simpa only [mem_union,or_assoc] using c.cover x

lemma sides (x : α) : x ∈ c.P ∨ x ∈ c.L ∨ x ∈ c.O := by
  simpa only [L,O,mem_union,or_assoc] using c.colors x

lemma noJ : D ⊆ c.U ∪ c.O ↔ Disjoint D c.J := by
  constructor
  · intro h
    exact (disjoint_union_left.mpr ⟨c.uj,c.jo.symm⟩).mono_left h
  · intro h x hx
    have := c.cover x
    simp only [U,O,mem_union] at this ⊢
    rcases this with (h' | h') | h'
    · exact .inl h'
    · exact False.elim (disjoint_left.mp h hx h')
    · exact .inr h'

lemma noO : D ⊆ c.P ∪ c.L ↔ Disjoint D c.O := by
  constructor
  · exact fun h => (disjoint_union_left.mpr ⟨c.po,c.lo⟩).mono_left h
  · intro h x hx
    exact mem_union.mpr ((or_assoc.mpr (c.sides x)).resolve_right (disjoint_left.mp h hx))

lemma noL : D ⊆ c.P ∪ c.O ↔ Disjoint D c.L := by
  constructor
  · exact fun h => (disjoint_union_left.mpr ⟨c.pl,c.lo.symm⟩).mono_left h
  · intro h x hx
    exact mem_union.mpr ((c.sides x).imp_right fun hh =>
      hh.resolve_left (disjoint_left.mp h hx))

abbrev omega (D : Finset α) :=
  ¬ Disjoint D (c.P ∪ c.O) ∧ ¬ Disjoint D c.L ∧ (Disjoint D c.J ∨ Disjoint D c.O)

abbrev tri (D : Finset α) :=
  ¬ Disjoint D c.U ∧ ¬ Disjoint D c.J ∧ ¬ Disjoint D c.O

abbrev flag (D : Finset α) :=
  ¬ Disjoint D c.U ∧ Disjoint D c.J ∧ ¬ Disjoint D c.G ∧ ¬ Disjoint D c.T

abbrev hidden (D : Finset α) :=
  ¬ Disjoint D c.U ∧ Disjoint D c.J ∧ ¬ Disjoint D c.G ∧ Disjoint D c.T

abbrev special (D : Finset α) := c.omega D ∨ c.tri D ∨ c.flag D

def source (D : Finset α) := if c.hidden D then c.U else ∅

/-- Ones of the normalized, displaced hidden incidence vector. -/
def marks (D A : Finset α) :=
  if D ⊆ c.source D ∪ A then ∅ else D ∩ (c.source D ∪ A)

def full (D : Finset α) : Atom α :=
  if c.omega D then .slots (D ∩ (c.P ∪ c.O)) (D ∩ c.L)
  else if c.tri D then .slots ∅ ∅
  else .mixed D

def held (v : α) (A D : Finset α) : Atom α :=
  if c.omega D then .slots ∅ (D ∩ c.L)
  else if c.tri D ∧ Disjoint D c.T then .slots ∅ {v}
  else if c.tri D ∨ c.flag D then .slots ∅ ∅
  else .mixed (replace v (c.marks D A) D)

lemma omega_without_O (h : Disjoint D c.O) :
    c.omega D ↔ ¬ Disjoint D c.P ∧ ¬ Disjoint D c.L := by
  simp [omega,disjoint_union_right,h]

lemma omega_with_O (h : ¬ Disjoint D c.O) :
    c.omega D ↔ ¬ Disjoint D c.R ∧ Disjoint D c.J := by
  simp only [omega,L,disjoint_union_right,h]
  tauto

lemma omega_U (h : c.omega D) : ¬ Disjoint D c.U := by
  by_cases ho : Disjoint D c.O
  · exact fun hn => ((c.omega_without_O ho).mp h).1 (disjoint_union_right.mp hn).1
  · exact fun hn => ((c.omega_with_O ho).mp h).1 (disjoint_union_right.mp hn).2

lemma special_U (h : c.special D) : ¬ Disjoint D c.U :=
  h.elim c.omega_U (fun h => h.elim And.left And.left)

lemma hidden_O (h : c.hidden D) : ¬ Disjoint D c.O :=
  fun hd => h.2.2.1 (disjoint_union_right.mp hd).1

lemma flag_O (h : c.flag D) : ¬ Disjoint D c.O :=
  fun hd => h.2.2.1 (disjoint_union_right.mp hd).1

lemma tri_not_omega (h : c.tri D) : ¬ c.omega D := by
  rw [c.omega_with_O h.2.2]
  exact fun hc => h.2.1 hc.2

lemma omega_out (h : ¬ Disjoint D c.O) (hj : Disjoint D c.J) :
    c.omega D ↔ ¬ Disjoint D c.R := by
  rw [c.omega_with_O h,and_iff_left hj]

end Colors

end Planar.Sweep.Local
end

-- Planar.FilterBoundary
section
/-!
# Data kept by the comparison of orders

There is one entry per demand occurrence. A marked demand has two
slots, including the ones at breaks. A tricolor demand carries a
separate flag.
-/

namespace Planar.Sweep.Local

open Finset
open scoped Classical

variable {α ι : Type*} [DecidableEq α]

abbrev Boundary (ι α : Type*) := ι → Bool × Option (Finset α × Finset α)

namespace Colors
variable (c : Colors α) (d : ι → Finset α)

noncomputable def boundary : Boundary ι α :=
  fun i => (decide (c.tri (d i)),
    if c.omega (d i) then some (d i ∩ (c.P ∪ c.O), d i ∩ c.L) else none)

lemma slot (i : ι) (h : c.omega (d i)) :
    (c.boundary d i).2 = some (d i ∩ (c.P ∪ c.O), d i ∩ c.L) := if_pos h

lemma unmarked (i : ι) (h : ¬ c.omega (d i)) :
    (c.boundary d i).2 = none := if_neg h

lemma tricolor (i : ι) : (c.boundary d i).1 = true ↔ c.tri (d i) :=
  decide_eq_true_iff

lemma boundary_full (i : ι) : c.full (d i) =
    match (c.boundary d i).2 with
    | some (P,L) => Atom.slots P L
    | none => if (c.boundary d i).1 then Atom.slots ∅ ∅ else Atom.mixed (d i) := by
  by_cases h : c.omega (d i)
  · simp [c.slot d i h,full,h]
  simp [c.unmarked d i h,full,h,tricolor]

end Colors
end Planar.Sweep.Local
end

-- Planar.FilterSource
section
/-!
# Data used to challenge a proposed boundary

Neither exterior shore has to be provided. The listed movements
stop just before the last group of the extended passage.
-/

namespace Planar.Sweep.Filter

structure Source (α ι : Type) where
  R : Finset α
  J : Finset α
  S : Finset α
  active : List (Finset α)
  boundary : Local.Boundary ι α

namespace Source

variable {α ι : Type} [DecidableEq α]

def sites (a : Source α ι) := a.R ∪ a.J ∪ a.S

structure Fits (a : Source α ι) (c : Local.Colors α) (d : ι → Finset α) : Prop where
  left : a.R = c.R
  center : a.J = c.J
  outer : a.S ⊆ c.T
  data : a.boundary = c.boundary d

theorem Fits.sites_eq {a : Source α ι} {c : Local.Colors α} {d : ι → Finset α}
    (h : a.Fits c d) : a.sites = c.L ∪ a.S := by
  rw [sites,h.left,h.center]
  rfl

end Source
end Planar.Sweep.Filter
end

-- Planar.SweepIncidenceOsc
section
/-!
# Oscillation inequalities

The unit indicator case recovers the binary demand. The submodular
inequality for arbitrary integer labels is used on pairs of potentials.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

theorem osc_neg (D : Finset α) (f : α → ℤ) : osc D (-f) = osc D f := by
  apply le_antisymm <;> apply osc_le (osc_nonneg ..)
  · intro x hx y hy
    simpa only [Pi.neg_apply,neg_sub_neg] using sub_le_osc hy hx f
  · intro x hx y hy
    simpa only [Pi.neg_apply,neg_sub_neg] using sub_le_osc hy hx (-f)

theorem osc_add (D : Finset α) (f g : α → ℤ) :
    osc D (f + g) ≤ osc D f + osc D g := by
  apply osc_le (add_nonneg (osc_nonneg ..) (osc_nonneg ..))
  intro x hx y hy
  have ha := sub_le_osc hx hy f
  have hb := sub_le_osc hx hy g
  simp only [Pi.add_apply]
  omega

theorem osc_translate (D : Finset α) (f : α → ℤ) (k : ℤ) :
    osc D (fun x => f x + k) = osc D f :=
  osc_congr (fun _ _ _ _ => add_sub_add_right_eq_sub ..)

theorem osc_submod (D : Finset α) (f g : α → ℤ) :
    osc D (fun x => min (f x) (g x)) + osc D (fun x => max (f x) (g x)) ≤
      osc D f + osc D g := by
  rcases D.eq_empty_or_nonempty with rfl|hn
  · simp
  obtain ⟨x,hx,y,hy,he⟩ := osc_eq_sub hn (fun t => min (f t) (g t))
  obtain ⟨a,ha,b,hb,hh⟩ := osc_eq_sub hn (fun t => max (f t) (g t))
  rw [he,hh]
  have h₁ := sub_le_osc hx hy f
  have h₂ := sub_le_osc hx hb f
  have h₃ := sub_le_osc ha hy f
  have h₄ := sub_le_osc ha hb f
  have h₅ := sub_le_osc hx hy g
  have h₆ := sub_le_osc hx hb g
  have h₇ := sub_le_osc ha hy g
  have h₈ := sub_le_osc ha hb g
  omega

variable [DecidableEq α]

theorem osc_pair (x y : α) (f : α → ℤ) : osc {x,y} f = |f x - f y| := by
  have hx : x ∈ ({x,y} : Finset α) := by simp
  have hy : y ∈ ({x,y} : Finset α) := by simp
  have hp := abs_nonneg (f x - f y)
  have he := le_abs_self (f x - f y)
  have he' := neg_le_abs (f x - f y)
  apply le_antisymm
  · apply osc_le hp
    intro a ha b hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> omega
  · have := sub_le_osc hx hy f
    have := sub_le_osc hy hx f
    rcases le_total (f x - f y) 0 with h|h
    · rw [abs_of_nonpos h]; omega
    · rw [abs_of_nonneg h]; omega

theorem ind_bounds (X : Finset α) (x : α) : 0 ≤ ind X x ∧ ind X x ≤ 1 :=
  bit_bounds _

theorem osc_ind (D X : Finset α) : osc D (ind X) = fee D X X := by
  rw [fee_state]
  apply le_antisymm
  · apply osc_le (bit_bounds _).1
    intro x hx y hy
    by_cases h : x ∈ X ∧ y ∉ X
    · have hs : Split D X := ⟨⟨x,hx,h.1⟩,y,hy,h.2⟩
      simp [ind,bit,h.1,h.2,hs]
    · have hh := (bit_bounds (Split D X)).1
      by_cases hx' : x ∈ X
      · simpa [ind,bit,hx',(not_and.mp h hx' |> not_not.mp)] using hh
      · have := ind_bounds X y
        have hn : ind X x = 0 := by simp [ind,bit,hx']
        omega
  · by_cases h : Split D X
    · obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := h
      simpa [ind,bit,hx',hy',show Split D X from ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩] using
        sub_le_osc hx hy (ind X)
    · simpa [bit,h] using osc_nonneg D (ind X)

end Planar.Sweep.Incidence
end

-- Planar.SweepIncidencePhi
section
/-!
# Weighted oscillation and potentials

The objective is unchanged by a common translation and is submodular
on integer-valued site potentials. All comparisons use the existing
refined weight type.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [Fintype ι]

theorem phi_le (hw : ∀ i, 0 ≤ w i) (h : ∀ i, osc (d i) (v i) ≤ osc (d i) (a i)) :
    phi d w v ≤ phi d w a :=
  sum_le_sum (fun i _ => zsmul_le_zsmul_left (hw i) (h i))

theorem phi_pair (hw : ∀ i, 0 ≤ w i) {c : ι → α → ℤ}
    (h : ∀ i, osc (d i) (v i) + osc (d i) (a i) ≤ osc (d i) (b i) + osc (d i) (c i)) :
    phi d w v + phi d w a ≤ phi d w b + phi d w c := by
  unfold phi
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← add_zsmul,← add_zsmul]
  exact zsmul_le_zsmul_left (hw i) (h i)

theorem phi_neg (d : ι → Finset α) (w : ι → Refined) (v : ι → α → ℤ) :
    phi d w (-v) = phi d w v := by
  simp only [phi,Pi.neg_apply,osc_neg]

theorem phi_add (hw : ∀ i, 0 ≤ w i) (d : ι → Finset α) (v a : ι → α → ℤ) :
    phi d w (v + a) ≤ phi d w v + phi d w a := by
  unfold phi
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← add_zsmul]
  exact zsmul_le_zsmul_left (hw i) (osc_add ..)

theorem phi_translate (d : ι → Finset α) (w : ι → Refined) (v : ι → α → ℤ)
    (z : α → ℤ) (k : ℤ) :
    phi d w (v + lift (fun x => z x + k)) = phi d w (v + lift z) := by
  apply Equivalent.phi_eq _ w
  intro i x _ y _
  simp only [Pi.add_apply,lift]
  omega

theorem phi_submod (hw : ∀ i, 0 ≤ w i) (d : ι → Finset α) (v : ι → α → ℤ)
    (z u : α → ℤ) :
    phi d w (v + lift (fun x => min (z x) (u x))) +
      phi d w (v + lift (fun x => max (z x) (u x))) ≤
      phi d w (v + lift z) + phi d w (v + lift u) := by
  apply phi_pair hw
  intro i
  have hm : (fun x => min (v i x + z x) (v i x + u x)) =
      (fun x => v i x + min (z x) (u x)) := by funext x; omega
  have hn : (fun x => max (v i x + z x) (v i x + u x)) =
      (fun x => v i x + max (z x) (u x)) := by funext x; omega
  have h := osc_submod (d i) (fun x => v i x + z x) (fun x => v i x + u x)
  rw [hm,hn] at h
  exact h

end Planar.Sweep.Incidence
end

-- Planar.SweepIncidenceBest
section
/-!
# Minimizers with identified protected sites

Fixing the common value to zero is a normalization. During descent
the common value may vary, so every feasible binary increment either
selects all protected sites or selects none of them.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

def Level (P : Finset α) (z : α → ℤ) := ∀ x ∈ P, ∀ y ∈ P, z x = z y

theorem Protected.level (h : Protected P z) : Level P z :=
  fun x hx y hy => (h x hx).trans (h y hy).symm

theorem Level.shift (h : Level P z) (k : ℤ) : Level P (fun x => z x + k) :=
  fun x hx y hy => congrArg (· + k) (h x hx y hy)

theorem Level.normalize (h : Level P z) (hx : x ∈ P) : Protected P (fun y => z y + -z x) :=
  fun y hy => by simp only [h y hy x hx,add_neg_cancel]

theorem Level.meet (h : Level P z) (h' : Level P u) :
    Level P (fun x => min (z x) (u x)) :=
  fun x hx y hy => congrArg₂ min (h x hx y hy) (h' x hx y hy)

theorem Level.join (h : Level P z) (h' : Level P u) :
    Level P (fun x => max (z x) (u x)) :=
  fun x hx y hy => congrArg₂ max (h x hx y hy) (h' x hx y hy)

variable [Fintype ι]

structure Best (d : ι → Finset α) (w : ι → Refined) (v : ι → α → ℤ)
    (P : Finset α) (z : α → ℤ) : Prop where
  level : Level P z
  le : ∀ u, Level P u → phi d w (v + lift z) ≤ phi d w (v + lift u)

theorem Best.shift (h : Best d w v P z) (k : ℤ) : Best d w v P (fun x => z x + k) :=
  ⟨h.level.shift k,fun _ hu => (phi_translate d w v z k).trans_le (h.le _ hu)⟩

theorem Best.minimum (h : Best d w v P z) (hp : Protected P z) : Minimum d w v P z :=
  ⟨hp,fun _ hu => h.le _ hu.level⟩

theorem Best.normalize (h : Best d w v P z) (hx : x ∈ P) :
    Minimum d w v P (fun y => z y + -z x) :=
  (h.shift _).minimum (h.level.normalize hx)

theorem Minimum.best (h : Minimum d w v P z) (hp : P.Nonempty) : Best d w v P z := by
  obtain ⟨x,hx⟩ := hp
  exact ⟨h.fixed.level,fun u hu => (h.le _ (hu.normalize hx)).trans_eq (phi_translate d w v u _)⟩

end Planar.Sweep.Incidence
end

-- Planar.SweepIncidenceUnique
section
/-!
# Uniqueness up to translation

It suffices for the refinement to distinguish adjacent potentials
agreeing at one site. Submodularity reduces any pair of minimizers
to such an adjacent pair. Thus large absolute label differences never
need distinct digits in the edge code.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

def UnitBox (z u : α → ℤ) := ∀ x, z x ≤ u x ∧ u x ≤ z x + 1

variable [Fintype ι]

def Detects (d : ι → Finset α) (w : ι → Refined) :=
  ∀ (v : ι → α → ℤ) (z u : α → ℤ), UnitBox z u →
    phi d w (v + lift z) = phi d w (v + lift u) → ∀ x, z x = u x → z = u

theorem Best.eq_price (h : Best d w v P z) (hu : Best d w v P u) :
    phi d w (v + lift z) = phi d w (v + lift u) :=
  le_antisymm (h.le _ hu.level) (hu.le _ h.level)

theorem Best.meet (h : Best d w v P z) (hu : Best d w v P u) (hw : ∀ i, 0 ≤ w i) :
    Best d w v P (fun x => min (z x) (u x)) := by
  refine ⟨h.level.meet hu.level,fun _ hy => ?_⟩
  exact (Model.cancel_le (phi_submod hw d v z u) (hu.le _ (h.level.join hu.level))).trans
    (h.le _ hy)

theorem Best.join (h : Best d w v P z) (hu : Best d w v P u) (hw : ∀ i, 0 ≤ w i) :
    Best d w v P (fun x => max (z x) (u x)) := by
  refine ⟨h.level.join hu.level,fun _ hy => ?_⟩
  apply le_trans _ (hu.le _ hy)
  exact (add_le_add_iff_left _).mp ((add_le_add (h.le _ (h.level.meet hu.level)) le_rfl).trans
    (phi_submod hw d v z u))

theorem Best.dominates (h : Best d w v P z) (hu : Best d w v P u) (hw : ∀ i, 0 ≤ w i)
    (hd : Detects d w) (hx : z x = u x) : ∀ y, u y ≤ z y := by
  let t (a : α) := min (z a + 1) (max (z a) (u a))
  have ht : Best d w v P t := (h.shift 1).meet (h.join hu hw) hw
  have he : z = t := hd _ _ _ (by intro a; unfold t; omega) (h.eq_price ht)
    x (by unfold t; omega)
  intro y
  have hh : z y = t y := congrFun he y
  unfold t at hh
  omega

theorem Best.unique (h : Best d w v P z) (hu : Best d w v P u) (hw : ∀ i, 0 ≤ w i)
    (hd : Detects d w) (hx : z x = u x) : z = u :=
  funext fun _ => le_antisymm (hu.dominates h hw hd hx.symm _) (h.dominates hu hw hd hx _)

theorem Minimum.unique (h : Minimum d w v P z) (hu : Minimum d w v P u)
    (hw : ∀ i, 0 ≤ w i) (hd : Detects d w) (hp : P.Nonempty) : z = u := by
  obtain ⟨x,hx⟩ := hp
  exact (h.best ⟨x,hx⟩).unique (hu.best ⟨x,hx⟩) hw hd ((h.fixed x hx).trans (hu.fixed x hx).symm)

end Planar.Sweep.Incidence
end

-- Planar.SweepIncidenceDetect
section
/-!
# Detecting adjacent potentials by ordinary edges

The absolute difference on an edge changes by at most one during a
box update. Equality of the refined coordinate forces all those
changes to vanish. A one-unit change at just one endpoint is then
impossible by parity.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

theorem place_delta {l : List ι} {f g : ι → ℤ}
    (h : ∀ i ∈ l, -1 ≤ g i - f i ∧ g i - f i ≤ 1)
    (he : place 16 l f = place 16 l g) : ∀ i ∈ l, f i = g i := by
  let q (i : ι) := (g i - f i) + 1
  have hh : place 16 l q = place 16 l (fun _ => 1) := by
    apply add_left_cancel (a := place 16 l f)
    rw [← place_add,he,← place_add]
    exact place_congr 16 fun i _ => by unfold q; omega
  have hq : ∀ i ∈ l, 0 ≤ q i ∧ q i < 16 := by
    intro i hi
    have := h i hi
    unfold q
    omega
  intro i hi
  have hx : q i = 1 := place_inj (by decide) hq (fun _ _ => by decide) hh i hi
  unfold q at hx
  omega

theorem UnitBox.delta (h : UnitBox z u) (D : Finset α) (f : α → ℤ) :
    -1 ≤ osc D (f + u) - osc D (f + z) ∧ osc D (f + u) - osc D (f + z) ≤ 1 := by
  rcases D.eq_empty_or_nonempty with rfl|hn
  · simp
  obtain ⟨x,hx,y,hy,he⟩ := osc_eq_sub hn (f + u)
  obtain ⟨a,ha,b,hb,hh⟩ := osc_eq_sub hn (f + z)
  have he' := sub_le_osc hx hy (f + z)
  have hh' := sub_le_osc ha hb (f + u)
  have := h x
  have := h y
  have := h a
  have := h b
  simp only [Pi.add_apply] at he hh he' hh'
  omega

theorem UnitBox.same [DecidableEq α] (h : UnitBox z u)
    (he : osc {x,y} (f + z) = osc {x,y} (f + u)) :
    z x = u x ↔ z y = u y := by
  rw [osc_pair,osc_pair] at he
  have := h x
  have := h y
  simp only [Pi.add_apply] at he
  rcases le_total (f x + z x - (f y + z y)) 0 with h₁|h₁ <;>
    rcases le_total (f x + u x - (f y + u y)) 0 with h₂|h₂
  · rw [abs_of_nonpos h₁,abs_of_nonpos h₂] at he; omega
  · rw [abs_of_nonpos h₁,abs_of_nonneg h₂] at he; omega
  · rw [abs_of_nonneg h₁,abs_of_nonpos h₂] at he; omega
  · rw [abs_of_nonneg h₁,abs_of_nonneg h₂] at he; omega

variable [DecidableEq α] [Fintype ι] {ord : List ι} {e : ι → α × α}

structure Ordinary (d : ι → Finset α) (w : ι → Refined) (ord : List ι)
    (e : ι → α × α) : Prop where
  paired : ∀ i ∈ ord, d i = {(e i).1,(e i).2}
  code : ∀ f : ι → ℤ, (ofLex (∑ i, f i • w i)).2 = place 16 ord f
  connected : Connects (ord.map e)

theorem Ordinary.detects (h : Ordinary d w ord e) : Detects d w := by
  intro v z u hu he x hx
  let f (z : α → ℤ) (i : ι) := osc (d i) (v i + z)
  have hc : place 16 ord (f z) = place 16 ord (f u) := by
    rw [← h.code,← h.code]
    exact congrArg (fun t => (ofLex t).2) he
  have hh := place_delta (fun i _ => hu.delta (d i) (v i)) hc
  have hs : ∀ e' ∈ ord.map e, (z e'.1 = u e'.1 ↔ z e'.2 = u e'.2) := by
    intro e' he'
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he'
    have h' := hh i hi
    rw [h.paired i hi] at h'
    exact hu.same h'
  exact funext fun y => (h.connected (fun i => z i = u i) hs x y).mp hx

end Planar.Sweep.Incidence
end

-- Planar.SweepIncidenceExists
section
/-!
# Existence without a priori bounds on the potentials

The two coordinates of each demand weight are nonnegative integers.
Minimize the integer coordinate first, then minimize the remaining
refinement among solutions with that first coordinate.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

def Positive (w : ι → Refined) := ∀ i, 0 ≤ (ofLex (w i)).1 ∧ 0 ≤ (ofLex (w i)).2

theorem Positive.le (h : Positive w) : ∀ i, 0 ≤ w i :=
  fun i => Prod.Lex.toLex_le_toLex'.mpr ⟨(h i).1,fun _ => (h i).2⟩

private theorem minimizeNat {A : Type*} (p : A → Prop) (h : ∃ a, p a) (f : A → ℤ)
    (hf : ∀ a, p a → 0 ≤ f a) : ∃ a, p a ∧ ∀ b, p b → f a ≤ f b := by
  classical
  have he : ∃ n : ℕ, ∃ a, p a ∧ (n : ℤ) = f a := by
    obtain ⟨a,ha⟩ := h
    exact ⟨_,a,ha,Int.toNat_of_nonneg (hf _ ha)⟩
  obtain ⟨a,ha,eq⟩ := Nat.find_spec he
  refine ⟨a,ha,fun b hb => ?_⟩
  have hh := Nat.find_min' he ⟨b,hb,Int.toNat_of_nonneg (hf _ hb)⟩
  have := hf b hb
  omega

variable [Fintype ι]

theorem Positive.cost (h : Positive w) (d : ι → Finset α) (v : ι → α → ℤ) :
    0 ≤ (ofLex (phi d w v)).1 ∧ 0 ≤ (ofLex (phi d w v)).2 := by
  unfold phi
  generalize (univ : Finset ι) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have h₁ := mul_nonneg (osc_nonneg (d i) (v i)) (h i).1
    have h₂ := mul_nonneg (osc_nonneg (d i) (v i)) (h i).2
    exact ⟨add_nonneg h₁ ih.1,add_nonneg h₂ ih.2⟩

theorem exists_best (h : Positive w) (d : ι → Finset α) (v : ι → α → ℤ) (P : Finset α) :
    ∃ z, Best d w v P z := by
  let F (z : α → ℤ) := ofLex (phi d w (v + lift z))
  obtain ⟨a,ha,hle⟩ := minimizeNat (Level P) ⟨fun _ => 0,fun _ _ _ _ => rfl⟩
    (fun z => (F z).1) (fun _ _ => (h.cost _ _).1)
  obtain ⟨b,⟨hb,he⟩,hle'⟩ := minimizeNat (fun z => Level P z ∧ (F z).1 = (F a).1)
    ⟨a,ha,rfl⟩ (fun z => (F z).2) (fun _ _ => (h.cost _ _).2)
  refine ⟨b,hb,fun y hy => ?_⟩
  exact Prod.Lex.toLex_le_toLex'.mpr
    ⟨he.trans_le (hle _ hy),fun hh => hle' y ⟨hy,(show (F b).1 = (F y).1 from hh).symm.trans he⟩⟩

end Planar.Sweep.Incidence
end

-- Planar.SweepIncidenceWeights
section
/-!
# The indexed weights of ordinary and facial demands

Lists index the ordinary edges in perturbation order and the charged
faces in any order. Separate indices allow every occurrence to carry
its own incidence labels.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

def total (l : List ι) (q : ι → ℤ) := (l.map q).sum

theorem total_add (l : List ι) (f g : ι → ℤ) :
    total l (f + g) = total l f + total l g := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    simp only [total,List.map_cons,List.sum_cons,Pi.add_apply] at ih ⊢
    omega

theorem total_nonneg {l : List ι} {f : ι → ℤ} (h : ∀ i ∈ l, 0 ≤ f i) :
    0 ≤ total l f := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    exact add_nonneg (h i (.head _)) (ih (fun _ hi => h _ (.tail _ hi)))

def code (ord fac : List ι) (t : ℕ) : (ι → ℤ) →+ Refined where
  toFun := fun f => toLex ((t : ℤ) * total ord f + total fac f,place 16 ord f)
  map_zero' := by
    have hz (l : List ι) : total l 0 = 0 := by
      induction l with
      | nil => rfl
      | cons i l ih => simp only [total,List.map_cons,List.sum_cons,Pi.zero_apply,zero_add] at ih ⊢; exact ih
    rw [hz,hz,mul_zero,add_zero,show (0 : ι → ℤ) = (fun _ => 0) from rfl,place_zero]
    rfl
  map_add' := by
    intro f g
    apply congrArg toLex
    apply Prod.ext
    · change (t : ℤ) * total ord (f + g) + total fac (f + g) = _
      rw [total_add,total_add,mul_add]
      exact add_add_add_comm ..
    · exact place_add 16 ord f g

variable [DecidableEq ι]

def unitAt (i j : ι) : ℤ := Demand.bit (j = i)

def weights (ord fac : List ι) (t : ℕ) : ι → Refined :=
  fun i => code ord fac t (unitAt i)

theorem weights_positive (ord fac : List ι) (t : ℕ) : Positive (weights ord fac t) := by
  intro i
  have hn (l : List ι) : ∀ j ∈ l, 0 ≤ unitAt i j := fun _ _ => (bit_bounds _).1
  exact ⟨add_nonneg (mul_nonneg (Int.natCast_nonneg t) (total_nonneg (hn ord)))
    (total_nonneg (hn fac)),place_nonneg (by decide) (hn ord)⟩

variable [Fintype ι]

theorem sum_unitAt (f : ι → ℤ) : ∑ i, f i • unitAt i = f := by
  funext j
  let ev : (ι → ℤ) →+ ℤ := {toFun := fun g => g j,map_zero' := rfl,map_add' := fun _ _ => rfl}
  change ev (∑ i, f i • unitAt i) = f j
  rw [map_sum,sum_eq_single j]
  · simp [ev,unitAt,bit]
  · intro i _ h
    simp [ev,unitAt,bit,Ne.symm h]
  · simp

theorem weights_code (ord fac : List ι) (t : ℕ) (f : ι → ℤ) :
    ∑ i, f i • weights ord fac t i = code ord fac t f := by
  have he := congrArg (code ord fac t) (sum_unitAt f)
  rw [map_sum] at he
  simpa only [map_zsmul,weights] using he

theorem weights_ordinary [DecidableEq α] {ord : List ι} {e : ι → α × α}
    (hd : ∀ i ∈ ord, d i = {(e i).1,(e i).2}) (hc : Connects (ord.map e))
    (fac : List ι) (t : ℕ) :
    Ordinary d (weights ord fac t) ord e :=
  ⟨hd,fun f => by rw [weights_code]; rfl,hc⟩

theorem phi_code (ord fac : List ι) (t : ℕ) (d : ι → Finset α) (v : ι → α → ℤ) :
    phi d (weights ord fac t) v = code ord fac t (fun i => osc (d i) (v i)) :=
  weights_code ..

end Planar.Sweep.Incidence
end

-- Planar.FilterPivot
section
/-!
# An exact pivot for signed threshold comparisons
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α ι : Type} [DecidableEq α] {M F H : Model α Refined}
    {L N P Q S T U W O X Y Z A B J D R G : Finset α} {q : Refined} {c : Colors α}
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {i : ι} {a : Atom α} {t : Bool}
variable [DecidableEq ι] {ord : List ι} {f g : ι → ℤ}

def pulse (i : ι) (t : Bool) (j : ι) : ℤ :=
  if j = i then if t then 1 else -1 else 0

lemma pulse_bound (i : ι) (t : Bool) (j : ι) : -1 ≤ pulse i t j ∧ pulse i t j ≤ 1 := by
  unfold pulse
  split_ifs <;> decide

omit [DecidableEq ι] in
lemma digit_zero (hf : ∀ i ∈ ord, -4 ≤ f i ∧ f i ≤ 4) (hz : place 16 ord f = 0) :
    ∀ i ∈ ord, f i = 0 := by
  induction ord with
  | nil => simp
  | cons i l ih =>
    rw [place_cons] at hz
    have hh := hf i (List.mem_cons_self ..)
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · omega
    exact ih (fun _ hx => hf _ (List.mem_cons_of_mem _ hx)) (by omega) _ h

theorem choose_pivot (hf : ∀ i ∈ ord, -4 ≤ f i ∧ f i ≤ 4) (hz : place 16 ord f ≠ 0) :
    ∃ i ∈ ord, ∃ t, ∀ g : ι → ℤ, (∀ j ∈ ord, -4 ≤ g j ∧ g j ≤ 4) → g i = 0 →
      place 16 ord g ≠ place 16 ord f ∧ place 16 ord g ≠ place 16 ord (pulse i t) ∧
        (place 16 ord g < place 16 ord f ↔ place 16 ord g < place 16 ord (pulse i t)) := by
  induction ord with
  | nil => exact (hz rfl).elim
  | cons a l ih =>
    have hh := hf a (List.mem_cons_self ..)
    have ht : ∀ i ∈ l, -4 ≤ f i ∧ f i ≤ 4 := fun _ h => hf _ (List.mem_cons_of_mem _ h)
    by_cases h : place 16 l f = 0
    · rw [place_cons,h] at hz
      have ha : a ∉ l := fun he => hz (by rw [digit_zero ht h a he]; decide)
      refine ⟨a,List.mem_cons_self ..,decide (0 < f a),?_⟩
      intro g hg hg₀
      have he : place 16 l (pulse a (decide (0 < f a))) = 0 := by
        rw [← place_zero 16 l]
        exact place_congr _ (fun j hj => if_neg (by rintro rfl; contradiction))
      rw [place_cons,place_cons,place_cons,h,he,hg₀]
      simp only [pulse,if_true,decide_eq_true_eq]
      split <;> omega
    obtain ⟨i,hi,t,hu⟩ := ih ht h
    refine ⟨i,List.mem_cons_of_mem _ hi,t,?_⟩
    intro g hg hg₀
    have hh' := hg a (List.mem_cons_self ..)
    have hv := hu g (fun _ h => hg _ (List.mem_cons_of_mem _ h)) hg₀
    have hw := pulse_bound i t a
    simp only [place_cons]
    omega

end Planar.Sweep.Local
end

-- Planar.TreeLocalClip
section
/-!
# Consecutive projections of competitive offers

The cap is inclusive, while each comparison comes with a strictly
larger threshold. Every surviving step is an intersection of an
original step. Its refined price falls strictly whenever its original
upper end changed.
-/

namespace Planar.Sweep.Local
open Finset Demand
variable {α : Type} [DecidableEq α] {M H : Model α Refined}
    {N U V W F G : Finset α} {q h : Refined} {p r t : List (Step α)}

def Chopped (M : Model α Refined) (F : Finset α) (p r : List (Step α)) : Prop :=
  ∀ e ∈ r, ∃ a ∈ p, e = (a.1 ∩ F,a.2 ∩ F) ∧ M.key e ≤ M.key a ∧
    (¬ a.2 ⊆ F → M.key e < M.key a)

lemma Chopped.trans (hr : Chopped M F p r) (ht : Chopped M G r t) :
    Chopped M (F ∩ G) p t := by
  intro e he
  obtain ⟨b,hb,hbe,hle,hlt⟩ := ht e he
  obtain ⟨a,ha,hab,h₁,h₂⟩ := hr b hb
  refine ⟨a,ha,by rw [hbe,hab];simp [inter_assoc],hle.trans h₁,?_⟩
  intro hn
  by_cases hs : a.2 ⊆ F
  · have hb' : b.2 = a.2 := by rw [hab];exact inter_eq_left.mpr hs
    exact (hlt (by rw [hb'];exact fun hg => hn (subset_inter hs hg))).trans_le h₁
  · exact hle.trans_lt (h₂ hs)

structure Saving (M : Model α Refined) (q : Refined) (U : Finset α) (p : List (Step α)) : Prop where
  passage : M.Passage ∅ U p
  cost : M.Under (· ≤ q) p
  saves : M.price U < M.price ∅

def Clip (M : Model α Refined) (q : Refined) (N F : Finset α) : Prop :=
  ∀ ⦃U p⦄, U ⊆ N → Saving M q U p →
    ∃ V r, V ⊆ U ∩ F ∧ Saving M q V r ∧ Chopped M F p r

lemma Clip.smaller (hc : Clip M q N F) (hu : U ⊆ N) : Clip M q U F :=
  fun _ _ ht => hc (ht.trans hu)

lemma Clip.trans (hc : Clip M q N F) (hd : Clip M q (N ∩ F) G) : Clip M q N (F ∩ G) := by
  intro U p hu hp
  obtain ⟨V,r,hv,hr,hr'⟩ := hc hu hp
  obtain ⟨W,t,hw,ht,ht'⟩ := hd (hv.trans (inter_subset_inter_right hu)) hr
  refine ⟨W,t,?_,ht,hr'.trans ht'⟩
  rw [← inter_assoc]
  exact hw.trans (inter_subset_inter_right hv)

lemma Clip.of_comparison (hl : M.Laws) (hz : M.price ∅ = 0)
    (hc : M.Comparison H ∅ N F h) (hh : q < h)
    (sep : ∀ X ⊆ N \ F, X ≠ ∅ → H.price X ≠ 0) :
    Clip M q N F := by
  intro U p hu hp
  have hb : M.Under (M.relative ∅ h) p := by
    intro e he
    simpa only [Model.relative,hz,sub_zero] using (hp.cost e he).trans_lt hh
  obtain ⟨W,r,t,he,hr⟩ := hc.clip hl hp.passage hb hu hp.saves
  have hpass := hp.passage
  rw [he] at hpass hb
  obtain ⟨X,hx,hxu⟩ := hpass.split
  have hw : W ⊆ U := (hr.passage.endpoint hx).symm ▸ hxu.subset
  have hh' := hr.projected hl hc.start (Model.under_append.mp hb).1
  have hd : Chopped M F p (project (· ∩ F) r) := by
    intro e he'
    obtain ⟨a,ha,_,rfl⟩ := mem_project.mp he'
    refine ⟨a,he.symm ▸ List.mem_append_left _ ha,rfl,hr.cost a ha,fun hn => ?_⟩
    have hs := (hr.passage.mem ha).2.2.1.trans (hw.trans hu)
    have hne := mt sdiff_eq_empty_iff_subset.mp hn
    have hs' : a.2 \ F ⊆ N \ F := fun _ hx =>
      mem_sdiff.mpr ⟨hs (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    exact hr.strict _ ha ((hc.nonneg hs (hr.extra _ ha)).lt_of_ne (sep _ hs' hne).symm)
  refine ⟨_,_,inter_subset_inter_right hw,⟨hh'.1,?_,hr.saving⟩,hd⟩
  intro e he'
  obtain ⟨a,ha,_,hle,_⟩ := hd e he'
  exact hle.trans (hp.cost a ha)

variable {v : α}

lemma last_eq (hp : M.Passage U V p) (h : ∀ e ∈ p, v ∉ e.1) {e : Step α}
    (he : e ∈ p) (hv : v ∈ e.2) : e.2 = V := by
  obtain ⟨q,r,rfl,_,hr⟩ := hp.split_step he
  cases hr with
  | nil => rfl
  | cons _ _ _ =>
    exact False.elim (h _ (List.mem_append_right _ (.tail _ List.mem_cons_self)) hv)

private lemma touched (hp : M.Passage U V p) (hv : v ∈ V) (hu : v ∉ U) :
    ∃ e ∈ p, v ∈ e.2 := by
  induction hp with
  | nil => exact (hu hv).elim
  | @cons S X T l _ _ _ ih =>
    by_cases h : v ∈ X
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨e,he,hv'⟩ := ih hv h
    exact ⟨e,.tail _ he,hv'⟩

lemma Chopped.last (hc : Chopped M F p r) (hp : M.Passage ∅ U p)
    (hr : M.Passage ∅ V r) (h : ∀ e ∈ p, v ∉ e.1) (hv : v ∈ V) :
    V = U ∩ F := by
  obtain ⟨e,he,hve⟩ := touched hr hv (notMem_empty _)
  have heq : e.2 = V := last_eq hr (by
    intro b hb h₀
    obtain ⟨c,hc',rfl,_⟩ := hc b hb
    exact h c hc' (mem_inter.mp h₀).1) he hve
  obtain ⟨a,ha,rfl,_⟩ := hc e he
  rw [← heq,← last_eq hp h ha (mem_inter.mp hve).1]

end Planar.Sweep.Local
end

-- Planar.TreeLocalBase
section
/-!
# Comparing hypothetical bases

Fixedness in the original model, with the original permissions,
suffices for a local projection whenever the local increments dominate
the original ones. The comparison base need not be reachable.
-/

namespace Planar.Sweep.Local

open Finset Demand
variable {α : Type} [DecidableEq α] {M H : Model α Refined}
    {N U V W F G T L : Finset α} {q h : Refined}

/-- The increment at F dominates the one at T on admissible extras. -/
def Dominates (M H : Model α Refined) (F T L : Finset α) :=
  ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ L →
    H.step (X ∪ T) (Y ∪ T) + M.price F ≤ M.step (X ∪ F) (Y ∪ F) + H.price T

/-- Enough fixedness and separation for one clipping step. -/
structure Barrier (H : Model α Refined) (q : Refined) (T L : Finset α) : Prop where
  clean : Disjoint L T
  sep : H.Separates T (L ∪ T)
  fixed : ∃ h, q < h ∧ H.Fixed (H.relative T h) T (L ∪ T)

lemma Barrier.smaller (hb : Barrier H q T L) (hs : U ⊆ L) : Barrier H q T U := by
  obtain ⟨h,hh,hf⟩ := hb.fixed
  exact ⟨hb.clean.mono_left hs,fun _ _ ha hb' hc =>
    hb.sep ha hb' (hc.trans (union_subset_union_left hs)),
    h,hh,hf.restrict (union_subset_union_left hs)⟩

lemma Barrier.nonzero (hb : Barrier H q T L) {X : Finset α} (hx : X ⊆ L)
    (hn : X ≠ ∅) : (H.extraModel T).price X ≠ 0 := by
  intro he
  have hh : H.price (X ∪ T) = H.price T := sub_eq_zero.mp he
  refine hb.sep Subset.rfl ?_ (union_subset_union_left hx) hh.symm
  refine ⟨subset_union_right,fun h => hn ?_⟩
  apply eq_empty_of_forall_notMem
  intro x hm
  exact disjoint_left.mp hb.clean (hx hm) (h (mem_union_left _ hm))

theorem Dominates.clip (hl : M.Laws) (hz : M.price ∅ = 0)
    (hh : H.Laws) (hp : M.permit = H.permit) (hn : N \ F ⊆ L)
    (hd : Dominates M H F T L) (hb : Barrier H q T L) :
    Clip M q N F := by
  obtain ⟨h,hq,hf⟩ := hb.fixed
  refine Clip.of_comparison (H := H.extraModel T) hl hz
    ⟨empty_subset _,Model.extraModel_price_empty,?_,?_,?_⟩ hq
    (fun X hx => hb.nonzero (hx.trans hn))
  · intro X Y _ _ _ he
    rw [hp] at he
    exact hh.hered (diff_move_subset X Y F) he
  · intro X Y _ hi hy
    have hi' : X \ F ⊆ Y \ F := fun _ hx =>
      mem_sdiff.mpr ⟨hi (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    have hy' : Y \ F ⊆ L := Subset.trans (fun _ hx =>
      mem_sdiff.mpr ⟨hy (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩) hn
    have hle := hd hi' hy'
    simp only [sdiff_union_self_eq_union] at hle
    rw [Model.extraModel,sub_add_eq_add_sub,sub_le_iff_le_add]
    exact hle
  · have hc := (hf.comparison hh (empty_subset T)).fixed
    exact hc.restrict (fun _ hx => mem_sdiff.mpr ⟨hn hx,disjoint_left.mp hb.clean (hn hx)⟩)

end Planar.Sweep.Local
end

-- Planar.TreeLocalExact
section
/-!
# Exact prices after restoring the old shore

Every full local step agrees with its restored proof step up to
the initial stationary price. No prescribed ordering of the chosen
sites is required here.
-/

namespace Planar.Sweep.Local

open Finset Demand Held Full
variable {α : Type*} [DecidableEq α] {D L P X Y : Finset α}

lemma hit_add_disjoint (hd : Disjoint D P) (Y : Finset α) :
    hit D (Y ∪ P) = hit D Y := by
  simp [hit,disjoint_union_right,hd]

lemma hit_restrict (hd : Disjoint Y P) (D L : Finset α) :
    hit (D ∩ (P ∪ L)) Y = hit (D ∩ L) Y := by
  rw [inter_union_distrib_left]
  simp [hit,disjoint_union_left,hd.symm.mono_left (show D ∩ P ⊆ P from inter_subset_right)]

lemma miss_restored (hd : D ⊆ P ∪ L) (hp : Disjoint P L) (X : Finset α) :
    miss D (X ∪ P) = miss (D ∩ L) X := by
  apply bit_eq.mpr
  apply not_congr
  constructor
  · intro h x hx
    obtain ⟨hd,hl⟩ := mem_inter.mp hx
    exact (mem_union.mp (h hd)).resolve_right (disjoint_left.mp hp.symm hl)
  · intro h x hx
    exact (mem_union.mp (hd hx)).elim (mem_union_right _)
      (fun hl => mem_union_left _ (h (mem_inter.mpr ⟨hx,hl⟩)))

lemma fee_eq_hit (h : X ⊆ Y) (hd : ¬ D ⊆ Y) :
    fee D X Y = hit D Y := by
  apply bit_eq.mpr
  constructor
  · rintro (hs | hs)
    · obtain ⟨x,hx,hx'⟩ := hs.1
      exact not_disjoint_iff.mpr ⟨x,hx,h hx'⟩
    · exact not_disjoint_iff.mpr hs.1
  · exact fun hn => .inr ⟨not_disjoint_iff.mp hn,not_subset.mp hd⟩

namespace Colors

variable (c : Colors α)

lemma miss_U (hj : Disjoint D c.J) (X : Finset α) :
    miss (D ∩ c.U) (X ∪ c.P) = miss (D ∩ c.L) X := by
  have he : D ∩ c.L = D ∩ c.U ∩ c.R := by
    ext x
    simp only [mem_inter,U,L,mem_union]
    exact ⟨fun ⟨h,h'⟩ => ⟨⟨h,.inr (h'.resolve_right (disjoint_left.mp hj h))⟩,
      h'.resolve_right (disjoint_left.mp hj h)⟩,fun ⟨⟨h,_⟩,h'⟩ => ⟨h,.inl h'⟩⟩
  rw [he]
  exact miss_restored inter_subset_right c.pr X

lemma old_U (hj : Disjoint D c.J) :
    miss (D ∩ c.U) c.P = miss (D ∩ c.L) ∅ := by
  simpa only [empty_union] using c.miss_U hj ∅

lemma near_step (h : X ⊆ Y) (hp : ¬ Disjoint D c.P) (ho : Disjoint D c.O) :
    fee D (X ∪ c.P) (Y ∪ c.P) = miss (D ∩ c.L) X := by
  rw [fee_eq_miss (union_subset_union h (Subset.refl _)) ?_,miss_restored (c.noO.mpr ho) c.pl]
  exact fun hh => hp (disjoint_union_right.mp hh).2

lemma near_old (hp : ¬ Disjoint D c.P) (ho : Disjoint D c.O) :
    fee D c.P c.P = miss (D ∩ c.L) ∅ := by
  simpa only [empty_union] using c.near_step (Subset.refl ∅) hp ho

lemma no_R_hits_P (hu : ¬ Disjoint D c.U) (hr : Disjoint D c.R) :
    ¬ Disjoint D c.P := fun hh => hu (disjoint_union_right.mpr ⟨hh,hr⟩)

lemma outside_step (h : X ⊆ Y) (hy : Disjoint Y c.P)
    (hp : ¬ Disjoint D c.P) (hl : Disjoint D c.L) :
    fee D X Y = hit (D ∩ c.O) Y := by
  have hn : ¬ D ⊆ Y := fun hh => hp (hy.mono_left hh)
  rw [fee_eq_hit h hn,← hit_restrict hy,
    inter_eq_left.mpr (c.noL.mpr hl)]

lemma full_across (h : X ⊆ Y) (hy : Disjoint Y c.P)
    (hu : ¬ Disjoint D c.U) (ho : ¬ Disjoint D c.O) (hj : Disjoint D c.J) :
    (c.full D).charge X Y =
      hit (D ∩ c.O) Y + miss (D ∩ c.L) X - miss (D ∩ c.L) ∅ := by
  unfold full
  split
  · rw [Atom.charge,hit_restrict hy]
  · rename_i hn
    have hr := not_not.mp (mt (c.omega_out ho hj).mpr hn)
    have hl : Disjoint D c.L := disjoint_union_right.mpr ⟨hr,hj⟩
    have ht : ¬ c.tri D := fun hh => hh.2.1 hj
    rw [if_neg ht,Atom.charge,c.outside_step h hy (c.no_R_hits_P hu hr) hl,
      disjoint_iff_inter_eq_empty.mp hl]
    simp [miss,bit]

lemma full_near (h : X ⊆ Y) (hy : Disjoint Y c.P)
    (hp : ¬ Disjoint D c.P) (ho : Disjoint D c.O) :
    (c.full D).charge X Y = miss (D ∩ c.L) X - miss (D ∩ c.L) ∅ := by
  unfold full
  split
  · rw [Atom.charge,hit_restrict hy,
      disjoint_iff_inter_eq_empty.mp ho]
    simp [hit,bit]
  · rename_i hn
    have hl := not_not.mp (fun h => hn ((c.omega_without_O ho).mpr ⟨hp,h⟩))
    have ht : ¬ c.tri D := fun hh => hh.2.2 ho
    rw [if_neg ht,Atom.charge,c.outside_step h hy hp hl,
      disjoint_iff_inter_eq_empty.mp hl,disjoint_iff_inter_eq_empty.mp ho]
    simp [hit,miss,bit]

theorem exact_full (D : Finset α) (h : X ⊆ Y) (hy : Disjoint Y c.P) :
    fullFee c.U c.O D (X ∪ c.P) (Y ∪ c.P) =
      (c.full D).charge X Y + fullFee c.U c.O D c.P c.P := by
  unfold fullFee
  split
  · rename_i hh
    by_cases hp : Disjoint D c.P
    · have ht : ¬ c.tri D := fun ht => hh.elim ht.1 ht.2.2
      have hw : ¬ c.omega D := fun hw => hh.elim (c.omega_U hw) (fun ho =>
        ((c.omega_without_O ho).mp hw).1 hp)
      rw [fee_add_disjoint hp hp,fee_disjoint hp hp,full,if_neg hw,if_neg ht,
        Atom.charge,add_zero]
    · have ho := hh.resolve_left (fun hu => hp (disjoint_union_right.mp hu).1)
      rw [c.near_step h hp ho,c.near_old hp ho,c.full_near h hy hp ho]
      omega
  · rename_i hh
    obtain ⟨hu,ho⟩ := not_or.mp hh
    simp only [c.noJ]
    split
    · rename_i hj
      have hp := c.po.symm.mono_left (show D ∩ c.O ⊆ c.O from inter_subset_right)
      rw [c.miss_U hj,c.old_U hj,hit_add_disjoint hp,hit_zero hp,
        c.full_across h hy hu ho hj]
      omega
    · rename_i hj
      have ht : c.tri D := ⟨hu,hj,ho⟩
      rw [full,if_neg (c.tri_not_omega ht),if_pos ht]
      simp [Atom.charge,hit,miss,bit]

end Colors

end Planar.Sweep.Local
end

-- Planar.MachineMovement
section
/-!
# Reading a movement list

The input list need not be an order or have disjoint movements. The
decoder first forms unions, then the check reads the actual successive
differences. An actual passage is recovered exactly from its movements.
-/

namespace Planar.Stack.Movement
open Planar.Sweep Finset
variable {V K : Type} [DecidableEq V] {M : Model V K} {L T N : Finset V}
    {p : List (Step V)}

def read (L : Finset V) : List (Finset V) → Finset V × List (Step V)
  | [] => (L,[])
  | D :: l =>
    let r := read (L ∪ D) l
    (r.1,(L,L ∪ D) :: r.2)

theorem read_length (L : Finset V) (l : List (Finset V)) : (read L l).2.length = l.length := by
  induction l generalizing L <;> simp [read, *]

theorem read_snoc (L : Finset V) (l : List (Finset V)) (D : Finset V) :
    read L (l ++ [D]) =
      ((read L l).1 ∪ D,(read L l).2 ++ [((read L l).1,(read L l).1 ∪ D)]) := by
  induction l generalizing L with
  | nil => rfl
  | cons a t ih => simp only [List.cons_append,read,ih]

theorem read_moves (h : M.Passage L T p) :
    read L (p.map (fun e => e.2 \ e.1)) = (T,p) := by
  induction h with
  | nil => rfl
  | @cons S X T p hx _ _ ih =>
    have e : S ∪ (X \ S) = X := by
      ext a
      rw [mem_union,mem_sdiff]
      exact ⟨fun h => h.elim (@hx.1 a) And.left,
        fun h => (em (a ∈ S)).imp_right fun hn => ⟨h,hn⟩⟩
    simp only [List.map_cons,read,e,ih]

def legal (M : Model V K) (e : Step V) := e.1 ⊂ e.2 ∧ M.permit (e.2 \ e.1)

theorem read_iff (M : Model V K) (L : Finset V) (l : List (Finset V)) :
    M.Passage L (read L l).1 (read L l).2 ↔ ∀ e ∈ (read L l).2, legal M e := by
  constructor
  · intro h e he
    exact ⟨(h.mem he).2.1,(h.mem he).2.2.2⟩
  · induction l generalizing L with
    | nil => exact fun _ => .nil _
    | cons D l ih =>
      intro h
      have hh := h _ List.mem_cons_self
      exact .cons hh.1 hh.2 (ih _ (fun e he => h e (.tail _ he)))

variable [LinearOrder K] {cap : K → Prop}

def Success (M : Model V K) (cap : K → Prop) (L N : Finset V) (l : List (Finset V)) :=
  let r := read L l
  r.1 ⊆ N ∧ M.Passage L r.1 r.2 ∧ M.Under cap r.2 ∧ M.price r.1 < M.price L

def Complete (M : Model V K) (cap : K → Prop) (L N : Finset V) (B : List (List (Finset V))) :=
  M.Gain cap L N → ∃ T p, M.Passage L T p ∧ T ⊆ N ∧ M.Under cap p ∧
    M.price T < M.price L ∧ p.map (fun e => e.2 \ e.1) ∈ B

theorem gain_iff {B : List (List (Finset V))} (h : Complete M cap L N B) :
    M.Gain cap L N ↔ ∃ l ∈ B, Success M cap L N l := by
  constructor
  · intro hg
    obtain ⟨T,p,hp,ht,hu,hl,hm⟩ := h hg
    refine ⟨_,hm,?_⟩
    simp only [Success,read_moves hp]
    exact ⟨ht,hp,hu,hl⟩
  · rintro ⟨l,_,ht,hp,hu,hl⟩
    exact ⟨_,ht,⟨_,hp,hu⟩,hl⟩

end Planar.Stack.Movement
end

-- Planar.SweepLex
section
/-!
# Lexicographically sorted keys

This checks the largest-difference formulation against the literal lists
of decreasing keys, including the case of a shorter equal initialSegment.
-/

namespace Planar.Sweep.Model

open Finset

variable {α K : Type*} [LinearOrder K] {M : Model α K}
  {S T U N : Finset α} {p q : List (Step α)}

def sortedKeys (M : Model α K) (p : List (Step α)) : List K :=
  (p.map M.key).mergeSort (fun a b => decide (b ≤ a))

theorem mem_sortedKeys {x : K} :
    x ∈ M.sortedKeys p ↔ ∃ e ∈ p, M.key e = x := by
  rw [sortedKeys, List.mem_mergeSort, List.mem_map]

theorem sortedKeys_pairwise (M : Model α K) (p : List (Step α)) :
    (M.sortedKeys p).Pairwise (fun a b => b ≤ a) := by
  have ht : ∀ a b c : K, decide (b ≤ a) = true → decide (c ≤ b) = true →
      decide (c ≤ a) = true := by
    intro a b c h h'
    exact decide_eq_true ((of_decide_eq_true h').trans (of_decide_eq_true h))
  have hs : ∀ a b : K, (decide (b ≤ a) || decide (a ≤ b)) = true := by
    intro a b
    simpa using le_total b a
  simpa only [sortedKeys, decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun a b => decide (b ≤ a)) ht hs (p.map M.key)

private theorem lex_of_difference {l r : List K} (hn : l.Nodup)
    (hr : r.Pairwise (fun a b => b ≤ a))
    (h : ∃ t ∈ r, t ∉ l ∧ ∀ x ∈ l, x ∉ r → x < t) : List.Lex (· < ·) l r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => simp at h
    | cons => exact .nil
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      obtain ⟨t, ht, hnt, hk⟩ := h
      obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
      obtain ⟨hbr, htail⟩ := List.pairwise_cons.mp hr
      rcases lt_trichotomy a b with hab | hab | hab
      · exact .rel hab
      · subst b
        apply List.Lex.cons
        apply ih hn htail
        have hne : t ≠ a := fun he => hnt (List.mem_cons.mpr (.inl he))
        refine ⟨t, (List.mem_cons.mp ht).resolve_left hne,
          fun h => hnt (List.mem_cons_of_mem _ h), ?_⟩
        intro x hx hnx
        apply hk x (List.mem_cons_of_mem _ hx)
        intro h
        rcases List.mem_cons.mp h with rfl | h
        · exact ha hx
        · exact hnx h
      · have hab' : a ∉ b :: r := by
          intro h
          rcases List.mem_cons.mp h with rfl | h
          · exact lt_irrefl _ hab
          · exact hab.not_ge (hbr _ h)
        have hlt := hk a (List.mem_cons_self ..) hab'
        have hle : t ≤ b := by
          rcases List.mem_cons.mp ht with rfl | h
          · exact le_rfl
          · exact hbr _ h
        exact (hlt.not_ge (hle.trans hab.le)).elim

variable [DecidableEq α]

omit [LinearOrder K] in
theorem SeparateKeys.on_passages (hk : M.SeparateKeys S N) (hp : M.Passage S T p)
    (hq : M.Passage S U q) (ht : T ⊆ N) (hu : U ⊆ N)
    {e a : Step α} (he : e ∈ p) (ha : a ∈ q) (hkey : M.key e = M.key a) : e = a := by
  obtain ⟨hx, hxy, hy, _⟩ := hp.mem he
  obtain ⟨hx', hxy', hy', _⟩ := hq.mem ha
  exact hk hx hxy (hy.trans ht) hx' hxy' (hy'.trans hu) hkey

theorem Passage.sortedKeys_nodup (hp : M.Passage S T p) (hk : M.SeparateKeys S N)
    (ht : T ⊆ N) : (M.sortedKeys p).Nodup := by
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  exact hp.nodup.map_on (fun _ he _ ha => hk.on_passages hp hp ht ht he ha)

theorem Better.lex (hb : M.Better p q) (hp : M.Passage S T p) (hq : M.Passage S U q)
    (hk : M.SeparateKeys S N) (ht : T ⊆ N) (hu : U ⊆ N) :
    List.Lex (· < ·) (M.sortedKeys p) (M.sortedKeys q) := by
  obtain ⟨a, ha, han, hkey⟩ := hb
  apply lex_of_difference (hp.sortedKeys_nodup hk ht) (M.sortedKeys_pairwise _)
  refine ⟨M.key a, mem_sortedKeys.mpr ⟨_, ha, rfl⟩, ?_, ?_⟩
  · intro hm
    obtain ⟨b, hb, he⟩ := mem_sortedKeys.mp hm
    exact han ((hk.on_passages hp hq ht hu hb ha he) ▸ hb)
  · intro x hx hnx
    obtain ⟨e, he, rfl⟩ := mem_sortedKeys.mp hx
    exact hkey e he (fun h => hnx (mem_sortedKeys.mpr ⟨_, h, rfl⟩))

theorem Passage.better_iff_lex (hp : M.Passage S T p) (hq : M.Passage S U q)
    (hk : M.SeparateKeys S N) (ht : T ⊆ N) (hu : U ⊆ N) :
    M.Better p q ↔ List.Lex (· < ·) (M.sortedKeys p) (M.sortedKeys q) := by
  refine ⟨fun hb => hb.lex hp hq hk ht hu, ?_⟩
  intro h
  rcases hp.compare hq hk ht hu with he | hb | hb
  · subst q
    exact (List.lex_irrefl lt_irrefl _ h).elim
  · exact hb
  · exact (List.lex_asymm (fun hlt => hlt.asymm) h (hb.lex hq hp hk hu ht)).elim

theorem Sorted.lex_min {goal : Finset α → Prop} (ho : M.Sorted S N goal T p)
    (hk : M.SeparateKeys S N) (hu : U ⊆ N) (hg : goal U) (hq : M.Passage S U q) :
    p = q ∨ List.Lex (· < ·) (M.sortedKeys p) (M.sortedKeys q) := by
  rcases ho.passage.compare hq hk ho.upper hu with he | hb | hb
  · exact .inl he
  · exact .inr (hb.lex ho.passage hq hk ho.upper hu)
  · exact (ho.best hu hg hq hb).elim

end Planar.Sweep.Model
end

-- Planar.TreeLocalOffer
section
/-!
# Comparing extended orders within classes

For every class keep its best complete local order. Returning all
contiguous portions in both directions includes all choices of breaks,
even if several different offers realize the winning order. The size of
the result is bounded in terms of the number of classes and sites.
-/

namespace Planar.Sweep.Local
open Stack.Movement Demand
open scoped Classical

variable {α κ : Type}

def cuts (l : List α) : List (List α) :=
  (List.range (l.length + 1)).map (fun n => l.take n)

def windows (l : List α) : List (List α) :=
  (cuts l).flatMap fun t => cuts t.reverse ++ (cuts t.reverse).map List.reverse

lemma mem_cuts {l t : List α} : t ∈ cuts l ↔ ∃ z, t ++ z = l := by
  constructor
  · intro ht
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨_,List.take_append_drop _ _⟩
  · rintro ⟨z,rfl⟩
    exact List.mem_map.mpr ⟨t.length,List.mem_range.mpr (by simp),by simp⟩

lemma inside (a b c : List α) :
    b ∈ windows (a ++ b ++ c) ∧ b.reverse ∈ windows (a ++ b ++ c) := by
  have ht : a ++ b ∈ cuts (a ++ b ++ c) := mem_cuts.mpr ⟨c,rfl⟩
  have hr : b.reverse ∈ cuts (a ++ b).reverse :=
    mem_cuts.mpr ⟨a.reverse,(List.reverse_append ..).symm⟩
  exact ⟨List.mem_flatMap.mpr ⟨_,ht,List.mem_append_right _
    (List.mem_map.mpr ⟨_,hr,List.reverse_reverse _⟩)⟩,
    List.mem_flatMap.mpr ⟨_,ht,List.mem_append_left _ hr⟩⟩

lemma flat_length {β : Type} (l : List α) (f : α → List β) (n : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun b hb => h b (.tail _ hb))) (h a List.mem_cons_self)

lemma length_windows (l : List α) :
    (windows l).length ≤ (l.length + 1) * (2 * (l.length + 1)) := by
  have h : (cuts l).length = l.length + 1 := by simp [cuts]
  conv => rhs; lhs; rw [← h]
  refine flat_length _ _ _ ?_
  intro t ht
  obtain ⟨b,hb⟩ := mem_cuts.mp ht
  simp only [List.length_append,List.length_map,List.length_reverse,cuts,List.length_range]
  have := congrArg List.length hb
  simp only [List.length_append] at this
  omega

lemma window_length {l t : List α} (ht : t ∈ windows l) : t.length ≤ l.length := by
  obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨a,ha⟩ := mem_cuts.mp hu
  have he : u.length + a.length = l.length := by rw [← List.length_append,ha]
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨b,hb⟩ := mem_cuts.mp ht
    have := congrArg List.length hb
    simp only [List.length_append,List.length_reverse] at this
    omega
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    obtain ⟨b,hb⟩ := mem_cuts.mp hv
    have := congrArg List.length hb
    simp only [List.length_append,List.length_reverse] at this
    rw [List.length_reverse]
    omega

abbrev Offer (κ α : Type) := κ × List (Finset α)

variable [DecidableEq α]

def moves (p : List (Step α)) := p.map (fun e => e.2 \ e.1)

def path (l : List (Finset α)) := (read ∅ l).2

def clean (u : Offer κ α) : Offer κ α := (u.1,moves (path u.2))

variable {M : κ → Model α Signed} {o : List (Offer κ α)} {u v : Offer κ α}

def Good (M : κ → Model α Signed) (u : Offer κ α) : Prop :=
  (M u.1).Passage ∅ (read ∅ u.2).1 (path u.2)

def Beats (M : κ → Model α Signed) (u v : Offer κ α) : Prop :=
  u.1 = v.1 ∧ (M u.1).Better (path u.2) (path v.2)

def Minimal (M : κ → Model α Signed) (o : List (Offer κ α)) (u : Offer κ α) : Prop :=
  ∀ v ∈ o, ¬ Beats M v u

noncomputable def best (M : κ → Model α Signed) (o : List (Offer κ α)) :=
  o.filter (fun u => decide (Minimal M o u))

lemma mem_best : u ∈ best M o ↔ u ∈ o ∧ Minimal M o u := by simp [best]

lemma keys [Fintype α] (f : Model α Refined) {l : List α} (hl : ∀ a, a ∈ l) (s : Bool) :
    (signed f l s).SeparateKeys ∅ Finset.univ := by
  intro a b _ ha _ _ hb _ he
  exact Prod.ext_iff.mpr (signed_inj (M := f) hl s ha.1 hb.1 he)

variable [Fintype α]

lemma best_unique
    (valid : ∀ a ∈ o, Good M a) (separate : ∀ k, (M k).SeparateKeys ∅ Finset.univ)
    (hu : u ∈ best M o) (hv : v ∈ best M o) (hk : u.1 = v.1) :
    path u.2 = path v.2 := by
  obtain ⟨hu,hu'⟩ := mem_best.mp hu
  obtain ⟨hv,hv'⟩ := mem_best.mp hv
  have hp := valid u hu
  have hq := valid v hv
  unfold Good at hp hq
  rw [← hk] at hq
  rcases hp.compare hq (separate u.1) (Finset.subset_univ _) (Finset.subset_univ _) with
    heq | hlt | hgt
  · exact heq
  · exact (hv' u hu ⟨hk,hlt⟩).elim
  · exact (hu' v hv ⟨hk.symm,by rwa [← hk]⟩).elim

variable [DecidableEq κ]

noncomputable def champions (M : κ → Model α Signed) (o : List (Offer κ α)) :=
  ((best M o).map clean).dedup

noncomputable def table (M : κ → Model α Signed) (o : List (Offer κ α)) :=
  ([] :: (champions M o).flatMap (fun x => windows x.2)).dedup

omit [Fintype α] in
lemma mem_champions : u ∈ champions M o ↔ ∃ v ∈ best M o, clean v = u := by
  simp [champions]

omit [Fintype α] in
lemma retained (hu : u ∈ best M o) {l : List (Finset α)}
    (hl : l ∈ windows (moves (path u.2))) : l ∈ table M o := by
  apply List.mem_dedup.mpr
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨clean u,mem_champions.mpr ⟨_,hu,rfl⟩,hl⟩)

omit [Fintype α] in
lemma empty_mem (M : κ → Model α Signed) (o : List (Offer κ α)) :
    [] ∈ table M o := List.mem_dedup.mpr List.mem_cons_self

lemma champion_length (valid : ∀ a ∈ o, Good M a)
    (hu : u ∈ champions M o) : u.2.length ≤ Fintype.card α := by
  obtain ⟨v,hv,rfl⟩ := mem_champions.mp hu
  have hp := valid v (mem_best.mp hv).1
  unfold Good at hp
  simpa only [clean,moves,List.length_map,Finset.card_empty,Nat.zero_add]
    using hp.length_le.trans (Finset.card_le_univ _)

lemma table_width (valid : ∀ a ∈ o, Good M a)
    {l : List (Finset α)} (hl : l ∈ table M o) : l.length ≤ Fintype.card α := by
  rcases List.mem_cons.mp (List.mem_dedup.mp hl) with rfl | hl
  · exact Nat.zero_le _
  · obtain ⟨u,hu,hl⟩ := List.mem_flatMap.mp hl
    exact (window_length hl).trans (champion_length valid hu)

lemma champion_count (valid : ∀ a ∈ o, Good M a)
    (separate : ∀ k, (M k).SeparateKeys ∅ Finset.univ)
    {C : Finset κ} (classes : ∀ u ∈ o, u.1 ∈ C) :
    (champions M o).length ≤ C.card := by
  have hn : (champions M o).Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup hn]
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_champions.mp (List.mem_toFinset.mp ha)
    exact classes v (mem_best.mp hv).1
  · intro a ha b hb he
    obtain ⟨u,hu,rfl⟩ := mem_champions.mp (List.mem_toFinset.mp ha)
    obtain ⟨v,hv,rfl⟩ := mem_champions.mp (List.mem_toFinset.mp hb)
    exact Prod.ext he (congrArg moves (best_unique valid separate hu hv he))

theorem table_length (valid : ∀ a ∈ o, Good M a)
    (separate : ∀ k, (M k).SeparateKeys ∅ Finset.univ)
    {C : Finset κ} (classes : ∀ u ∈ o, u.1 ∈ C) :
    (table M o).length ≤ C.card * ((Fintype.card α + 1) * (2 * (Fintype.card α + 1))) + 1 := by
  unfold table
  apply (List.dedup_sublist _).length_le.trans
  rw [List.length_cons]
  refine Nat.succ_le_succ (le_trans ?_ (Nat.mul_le_mul_right _ (champion_count valid separate classes)))
  refine flat_length _ _ _ ?_
  intro u hu
  have h := Nat.succ_le_succ (champion_length valid hu)
  exact (length_windows _).trans (Nat.mul_le_mul h (Nat.mul_le_mul_left 2 h))

end Planar.Sweep.Local
end

-- Planar.SweepRank
section
/-!
# The crossing recursion

The binary decomposition has exactly two children at each nonsingleton
node. Changing the fixed shore consumes the entire parent crossing from
the free domain. These two kinds of recursion decrease the same natural
number rank.
-/

namespace Planar.Sweep

open Finset

def rank (m b : ℕ) := (m - 2)^2 / 4 + b

theorem rank_bound {m b : ℕ} (h : b ≤ m) : rank m b ≤ m^2 / 4 + 1 := by
  unfold rank
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ m =>
      have he : (m + 2)^2 = m^2 + 4*m + 4 := by
        simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm m 2]
        omega
      change (m + 2 - 2)^2 / 4 + b ≤ (m + 2)^2 / 4 + 1
      rw [he, Nat.add_sub_cancel]
      omega

theorem rank_split {m b c : ℕ} (h : c < b) : rank m c < rank m b :=
  Nat.add_lt_add_left h _

theorem rank_child {m b n c : ℕ} (hb : 2 ≤ b) (h : n + b ≤ m) (hc : c ≤ n) :
    rank n c < rank m b := by
  have hn : n ≤ m - 2 := by omega
  have hs : n ^ 2 ≤ (m - 2)^2 := by
    rw [pow_two, pow_two]
    exact Nat.mul_le_mul hn hn
  have := rank_bound hc
  unfold rank at *
  omega

variable {α K : Type*} [DecidableEq α] {L N S T U X Y O : Finset α}

theorem split_sizes (hs : S ⊂ U) (hu : U ⊂ T) :
    (U \ S).card < (T \ S).card ∧ (T \ U).card < (T \ S).card := by
  rw [card_sdiff_of_subset hs.1, card_sdiff_of_subset (hs.1.trans hu.1),
    card_sdiff_of_subset hu.1]
  have h₁ := card_lt_card hs
  have h₂ := card_lt_card hu
  omega

theorem child_size [Fintype α] (hl : L ⊆ X) (hx : X ⊆ S) (hs : S ⊆ T) (ht : T ⊆ N)
    (hd : Disjoint S O) :
    (Model.child O X \ Model.child O S).card + (T \ S).card ≤ (N \ L).card := by
  rw [Model.child_diff hx hd, add_comm, ← card_union_of_disjoint
    (show Disjoint (T \ S) (S \ X) from disjoint_left.mpr
      fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1),
    sdiff_union_sdiff_cancel hs hx]
  exact card_le_card (sdiff_subset_sdiff ht hl)

namespace Model

variable [LinearOrder K] [Fintype α] {M : Model α K} {p q r : List (Step α)}

/-- In a binary decomposition the earlier child is read in reversed
coordinates and both children point toward the cheaper end. -/
inductive SplitTree : Model α K → Finset α → Finset α → List (Step α) → ℕ → Prop
  | leaf {M : Model α K} {S T : Finset α} {p : List (Step α)} : M.Departure S T p → p.length = 1 → SplitTree M S T p 1
  | fork {M : Model α K} {S T U : Finset α} {q r : List (Step α)} {m n : ℕ} : M.Departure S T (q ++ r) → M.Passage S U q →
      S ⊂ U → U ⊂ T →
      SplitTree M.reverse Uᶜ Sᶜ (revPass q) m → SplitTree M U T r n →
      SplitTree M S T (q ++ r) (m + n + 1)

omit [Fintype α] in
theorem Departure.length_pos (hd : M.Departure S T p) : 0 < p.length := by
  have hp := hd.passage
  cases hp with
  | nil => exact (lt_irrefl _ hd.saving).elim
  | cons => exact Nat.succ_pos _

theorem Departure.binary_tree (hd : M.Departure S T p) (hs : M.Separates S T) :
    SplitTree M S T p (2 * p.length - 1) := by
  induction hn : p.length using Nat.strong_induction_on generalizing M S T p
  rename_i n ih
  ·
    have hpos := hd.length_pos
    by_cases h : p.length = 1
    · rw [← hn, h]
      exact .leaf hd h
    obtain ⟨U, q, r, rfl, hw, hsu, hut, hq, hr, _, _⟩ := hd.split hs (by omega)
    have hq' := hq.length_pos
    have hr' := hr.length_pos
    have hlen : (revPass q).length = q.length := by simp [revPass]
    rw [List.length_append] at hn
    have hleft := ih (revPass q).length (by omega) hq
      (hs.restrict Subset.rfl hut.1).reverse rfl
    have hright := ih r.length (by omega) hr (hs.restrict hsu.1 Subset.rfl) rfl
    rw [show 2 * n - 1 = (2 * (revPass q).length - 1) + (2 * r.length - 1) + 1 by omega]
    exact .fork hd hw hsu hut hleft hright

end Model

end Planar.Sweep
end

-- Planar.SweepTable
section
/-!
# Round invariant for the table of crossings

A request names the number of free sites in its reference, the number
of sites in the crossing, and the oriented steps including the final
one. Only the ordered moving sets before that final step are stored.
No request, sign, price, or rank has to be recoverable from a row.
-/

namespace Planar.Sweep.Table

open Finset

abbrev Order (α : Type*) := List (Finset α)
abbrev Entries (α : Type*) := List (Order α)
abbrev Requests (α : Type*) := ℕ → ℕ → List (Step α) → Prop

def rounds (α : Type*) [Fintype α] := (Fintype.card α)^2 / 4 + 1

variable {α R : Type*} [DecidableEq α]

def movements (p : List (Step α)) : Order α := p.map (fun e => e.2 \ e.1)

def proper (p : List (Step α)) : Order α := movements p.dropLast

theorem proper_append (p : List (Step α)) (e : Step α) :
    proper (p ++ [e]) = movements p := by simp [proper]

def Before (asks : Requests α) (m b : ℕ) (B : Entries α) :=
  ∀ n c p, asks n c p → rank n c < rank m b → proper p ∈ B

def Covers (asks : Requests α) (t : ℕ) (B : Entries α) :=
  ∀ m b p, asks m b p → rank m b ≤ t → proper p ∈ B

variable [Fintype α]

def Admissible (asks : Requests α) :=
  ∀ m b p, asks m b p → 0 < b ∧ b ≤ m ∧ m ≤ Fintype.card α

structure Sized (limit : ℕ) (B : Entries α) : Prop where
  rows : B.length ≤ limit
  width : ∀ a ∈ B, a.length ≤ Fintype.card α

structure ok (limit : ℕ) (asks : Requests α) (t : ℕ) (B : Entries α) : Prop
    extends Sized limit B where
  covers : Covers asks t B

structure Round (limit : ℕ) (asks : Requests α) (B C : Entries α) : Prop
    extends Sized limit C where
  produces : ∀ m b p, asks m b p → Before asks m b B → proper p ∈ C

/-- At the root we only use the order of the proper initialSegment. -/
def Read (start : List (Step α) → Prop) (B C : Entries α) :=
  ∀ p, start p → proper p ∈ B → movements p ∈ C

variable {asks : Requests α} {limit t : ℕ} {B C : Entries α}

theorem init (limit : ℕ) (h : Admissible asks) : ok limit asks 0 [] := by
  refine ⟨⟨Nat.zero_le _,by simp⟩,?_⟩
  intro m b p hp hr
  have := (h m b p hp).1
  unfold rank at hr
  omega

theorem step (h : ok limit asks t B) (r : Round limit asks B C) :
    ok limit asks (t + 1) C := by
  refine ⟨r.toSized,?_⟩
  intro m b p hp hr
  exact r.produces _ _ _ hp fun n c q hq hlt => h.covers n c q hq (by omega)

theorem final (h : Admissible asks) (hb : ok limit asks (rounds α) B)
    {m b : ℕ} {p : List (Step α)} (hp : asks m b p) : proper p ∈ B := by
  obtain ⟨_,hbm,hm⟩ := h m b p hp
  have hsq : m^2 ≤ (Fintype.card α)^2 := by
    rw [pow_two,pow_two]
    exact Nat.mul_le_mul hm hm
  exact hb.covers m b p hp ((rank_bound hbm).trans (by unfold rounds; omega))

variable [LinearOrder R]

def Output (M : Model α R) (cap : R → Prop) (L N : Finset α) (C : Entries α) :=
  M.Gain cap L N → ∃ T p, M.Passage L T p ∧ T ⊆ N ∧ M.Under cap p ∧
    M.price T < M.price L ∧ movements p ∈ C

theorem output (h : Admissible asks) (hb : ok limit asks (rounds α) B)
    {start : List (Step α) → Prop} (hr : Read start B C)
    {M : Model α R} {cap : R → Prop} {L N : Finset α}
    (root : M.Gain cap L N → ∃ T p m b, M.Passage L T p ∧ T ⊆ N ∧ M.Under cap p ∧
      M.price T < M.price L ∧ start p ∧ asks m b p) : Output M cap L N C := by
  intro hg
  obtain ⟨T,p,m,b,hp,ht,hu,hl,hs,ha⟩ := root hg
  exact ⟨T,p,hp,ht,hu,hl,hr p hs (final h hb ha)⟩

end Planar.Sweep.Table
end

-- Planar.TreeLocalRetention
section
/-!
# Retaining a complete local order

Compare a winning order to the true one using the largest differing
step. A step found in both orders survives unchanged under restriction,
since its upper end is already in the true domain. A step strictly
below the first difference remains strictly below its restored image.
-/

namespace Planar.Sweep.Local

variable {α β κ K J : Type} [LinearOrder K] [LinearOrder J]
    {L : Model α K} {R : Model β J} {p q : List (Step α)} {P Q : List (Step β)}
    {f : Step α → Step β}

/-- Exact images of the true offers and a bound on a rival after
restriction and restoration. The comparison only needs
strict inequalities against steps of the true offer. -/
structure Restored (L : Model α K) (R : Model β J) (f : Step α → Step β)
    (p q : List (Step α)) (P Q : List (Step β)) : Prop where
  images : ∀ a ∈ p, f a ∈ P
  injective : ∀ a ∈ p, ∀ b ∈ p, f a = f b → a = b
  covers : ∀ u ∈ Q, ∃ a ∈ q, (a ∈ p ∧ f a = u) ∨
    (a ∉ p ∧ ∀ b ∈ p, L.key a < L.key b → R.key u < R.key (f b))

theorem Restored.better (h : Restored L R f p q P Q) (hb : L.Better q p) :
    R.Better Q P := by
  obtain ⟨e,he,hne,ht⟩ := hb
  refine ⟨f e,h.images e he,?_,?_⟩
  · intro hm
    obtain ⟨a,ha,⟨hap,heq⟩ | ⟨hap,hle⟩⟩ := h.covers _ hm
    · exact hne ((h.injective a hap e he heq) ▸ ha)
    · exact (hle e he (ht a ha hap)).false
  · intro u hu hnu
    obtain ⟨a,ha,⟨hap,rfl⟩ | ⟨hap,hle⟩⟩ := h.covers _ hu
    · exact (hnu (h.images a hap)).elim
    · exact hle e he (ht a ha hap)

variable [DecidableEq α] {M : κ → Model α Demand.Signed} {o : List (Offer κ α)}
    {u : Offer κ α}

theorem minimal_of_sorted [DecidableEq β] {S T N : Finset β} {goal : Finset β → Prop}
    (ho : R.Sorted S N goal T P)
    (transfer : ∀ v ∈ o, Beats M v u → ∃ U Q, U ⊆ N ∧ goal U ∧ R.Passage S U Q ∧
      Restored (M u.1) R f (path u.2) (path v.2) P Q) :
    Minimal M o u := by
  intro v hv hb
  obtain ⟨U,Q,hu,hgoal,hp,hr⟩ := transfer v hv hb
  obtain ⟨hk,hh⟩ := hb
  rw [hk] at hh
  exact ho.best hu hgoal hp (hr.better hh)

variable [Fintype α] [DecidableEq κ]

def limit (n k : ℕ) := k * ((n + 1) * (2 * (n + 1))) + 1

theorem round {asks : Table.Requests α} {B : Table.Entries α} {k : ℕ}
    (valid : ∀ a ∈ o, Good M a) (separate : ∀ c, (M c).SeparateKeys ∅ Finset.univ)
    {C : Finset κ} (classes : ∀ u ∈ o, u.1 ∈ C) (count : C.card ≤ k)
    (offers : ∀ m b p, asks m b p → Table.Before asks m b B →
      Table.proper p = [] ∨ ∃ u ∈ o, Minimal M o u ∧
        Table.proper p ∈ windows (moves (path u.2))) :
    Table.Round (limit (Fintype.card α) k) asks B (table M o) := by
  refine ⟨⟨(table_length valid separate classes).trans ?_,fun _ => table_width valid⟩,?_⟩
  · exact Nat.succ_le_succ (Nat.mul_le_mul_right _ count)
  · intro m b p hp hbefore
    rcases offers m b p hp hbefore with he | ⟨u,hu,hm,hw⟩
    · rw [he]; exact empty_mem _ _
    · exact retained (mem_best.mpr ⟨hu,hm⟩) hw

end Planar.Sweep.Local
end

-- Planar.TreeLocalSeed
section
/-!
# The protected seed preserves the final tie break

All restored steps acquire the common old shore. A step that moves
the seed also acquires the displaced sites as moving. They occur below
the seed in the site code, so this extra change cannot reverse a
comparison between two steps.
-/

namespace Planar.Sweep.Local
open Finset Demand

variable {α : Type} {l : List α} {v : α} {P D G : Finset α}

/-- The suffix beginning at the chosen occurrence of the seed misses
all displaced sites. No seed condition is needed in the full case. -/
def Protected (l : List α) (v : α) (D : Finset α) : Prop :=
  D = ∅ ∨ ∃ a b, l = a ++ v :: b ∧ ∀ x ∈ v :: b, x ∉ D

lemma highest (h : ∃ v ∈ l, v ∈ G) :
    ∃ v ∈ G, ∃ a b, l = a ++ v :: b ∧ ∀ x ∈ b, x ∉ G := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases ht : ∃ v ∈ l, v ∈ G
    · obtain ⟨v,hv,a,b,rfl,hb⟩ := ih ht
      exact ⟨v,hv,x :: a,b,rfl,hb⟩
    · obtain ⟨v,hv,hg⟩ := h
      have he := (List.mem_cons.mp hv).resolve_right (fun h => ht ⟨_,h,hg⟩)
      subst v
      exact ⟨x,hg,[],l,rfl,fun y hy h => ht ⟨_,hy,h⟩⟩

lemma protected_seed (hl : ∀ a, a ∈ l) (hg : G.Nonempty) :
    ∃ v ∈ G, ∀ D ⊆ G, v ∉ D → Protected l v D := by
  obtain ⟨x,hx⟩ := hg
  obtain ⟨v,hv,a,b,he,hb⟩ := highest ⟨x,hl x,hx⟩
  refine ⟨v,hv,fun D h hvd => .inr ⟨a,b,he,?_⟩⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hvd
  · exact fun hn => hb _ hy (h hn)

variable [DecidableEq α] {a b : Step α}

/-- Comparing the digits from the seed upwards suffices whenever
the digits of the seed already differ. -/
private lemma high (s : Bool) (x y : Step α) (r t : List α)
    (h : digit s x.1 x.2 v ≠ digit s y.1 y.2 v) :
    siteCode (r ++ v :: t) s x.1 x.2 < siteCode (r ++ v :: t) s y.1 y.2 ↔
      siteCode (v :: t) s x.1 x.2 < siteCode (v :: t) s y.1 y.2 := by
  unfold siteCode
  induction r with
  | nil => rfl
  | cons z r ih =>
    have hn : place 3 (r ++ v :: t) (digit s x.1 x.2) ≠
        place 3 (r ++ v :: t) (digit s y.1 y.2) := by
      intro he
      exact h (place_inj (by decide : (0 : ℤ) < 3)
        (fun i _ => digit_bound s x.1 x.2 i) (fun i _ => digit_bound s y.1 y.2 i)
        he v (by simp))
    rw [← ih,List.cons_append,place_cons,place_cons]
    have := digit_bound s x.1 x.2 z
    have := digit_bound s y.1 y.2 z
    omega

def restore (P D : Finset α) (v : α) (X : Finset α) :=
  (if v ∈ X then X ∪ D else X) ∪ P

def imageStep (P D : Finset α) (v : α) (e : Step α) : Step α :=
  (restore P D v e.1,restore P D v e.2)

structure Free (P D : Finset α) (v : α) (e : Step α) : Prop where
  inc : e.1 ⊆ e.2
  old : Disjoint e.2 P
  hidden : Disjoint e.2 D
  seed : D = ∅ ∨ v ∉ e.1

def addMoves (D : Finset α) (v : α) (e : Step α) : Step α :=
  (e.1,if v ∈ e.2 then e.2 ∪ D else e.2)

lemma addMoves_low (h : Free P D v a) :
    (addMoves D v a).1 ⊆ (addMoves D v a).2 := by
  unfold addMoves
  split
  · exact h.inc.trans subset_union_left
  · exact h.inc

lemma addMoves_old (h : Free P D v a) (hd : Disjoint D P) :
    Disjoint (addMoves D v a).2 P := by
  unfold addMoves
  split
  · exact disjoint_union_left.mpr ⟨h.old,hd⟩
  · exact h.old

lemma shifted (s : Bool) (l : List α) (h : Free P D v a) (hd : Disjoint D P) :
    siteCode l s (imageStep P D v a).1 (imageStep P D v a).2 =
      siteCode l s (addMoves D v a).1 (addMoves D v a).2 + place 3 l (increment s P) := by
  have he : restore P D v a.1 = a.1 ∪ P := by
    rcases h.seed with he | he <;> simp [restore,he]
  rw [← siteCode_shift _ _ (addMoves_low h) (addMoves_old h hd)]
  exact congrArg (fun U => siteCode l s U (restore P D v a.2)) he

lemma common_move (s : Bool) (l : List α) (ha : Free P D v a) (hb : Free P D v b)
    (hv : v ∈ a.2 ↔ v ∈ b.2) :
    siteCode l s (addMoves D v a).1 (addMoves D v a).2 + siteCode l s b.1 b.2 =
      siteCode l s (addMoves D v b).1 (addMoves D v b).2 + siteCode l s a.1 a.2 := by
  unfold siteCode
  rw [← place_add,← place_add]
  apply place_congr
  intro x _
  by_cases hx : x ∈ D
  · have hxa : x ∉ a.2 := fun h => disjoint_left.mp ha.hidden h hx
    have hxb : x ∉ b.2 := fun h => disjoint_left.mp hb.hidden h hx
    have hxa' : x ∉ a.1 := fun h => hxa (ha.inc h)
    have hxb' : x ∉ b.1 := fun h => hxb (hb.inc h)
    simp only [addMoves,hv,digit,hxa,hxb,hxa',hxb',↓reduceIte]
    split <;> simp [hx]
  · have hh (e : Step α) :
        digit s (addMoves D v e).1 (addMoves D v e).2 x = digit s e.1 e.2 x := by
      unfold addMoves
      split <;> simp [digit,hx]
    rw [hh,hh,add_comm]

private lemma protected_code (s : Bool) (t : List α) (h : ∀ x ∈ t, x ∉ D) (a : Step α) :
    siteCode t s (addMoves D v a).1 (addMoves D v a).2 = siteCode t s a.1 a.2 := by
  apply place_congr
  intro x hx
  unfold addMoves
  split <;> simp [digit,h x hx]

theorem site_compare (s : Bool) (ha : Free P D v a) (hb : Free P D v b)
    (hd : Disjoint D P) (h : Protected l v D) :
    siteCode l s (imageStep P D v a).1 (imageStep P D v a).2 <
        siteCode l s (imageStep P D v b).1 (imageStep P D v b).2 ↔
      siteCode l s a.1 a.2 < siteCode l s b.1 b.2 := by
  rw [shifted s l ha hd,shifted s l hb hd,add_lt_add_iff_right]
  by_cases he : D = ∅
  · simp [addMoves,he]
  by_cases hv : v ∈ a.2 ↔ v ∈ b.2
  · have := common_move s l ha hb hv
    omega
  obtain ⟨r,t,rfl,ht⟩ := h.resolve_left he
  have hn : digit s a.1 a.2 v ≠ digit s b.1 b.2 v :=
    fun e => hv (digit_inj s ha.inc hb.inc v e).2
  have hn' : digit s (addMoves D v a).1 (addMoves D v a).2 v ≠
      digit s (addMoves D v b).1 (addMoves D v b).2 v := by
    intro eq
    have hh := (digit_inj s (addMoves_low ha) (addMoves_low hb) v eq).2
    apply hv
    by_cases hx : v ∈ a.2 <;> by_cases hy : v ∈ b.2 <;> simp [addMoves,hx,hy] at hh ⊢
  rw [high s _ _ r t hn',high s _ _ r t hn,
    protected_code s _ ht a,protected_code s _ ht b]

lemma remove_restored {X : Finset α} (hp : Disjoint X P) (hd : Disjoint X D) :
    restore P D v X \ (P ∪ D) = X := by
  ext x
  by_cases hx : x ∈ X
  · have h₁ := disjoint_left.mp hp hx
    have h₂ := disjoint_left.mp hd hx
    unfold restore
    split <;> simp [hx,h₁,h₂]
  · unfold restore
    split <;> simp [hx] <;> tauto

lemma image_injective (ha : Free P D v a) (hb : Free P D v b)
    (h : imageStep P D v a = imageStep P D v b) : a = b := by
  have he (e : Step α) (hf : Free P D v e) :
      ((imageStep P D v e).1 \ (P ∪ D),(imageStep P D v e).2 \ (P ∪ D)) = e :=
    Prod.ext (remove_restored (hf.old.mono_left hf.inc) (hf.hidden.mono_left hf.inc))
      (remove_restored hf.old hf.hidden)
  exact (he a ha).symm.trans (by rw [h];exact he b hb)

end Planar.Sweep.Local
end

-- Planar.TreeLocalRestore
section
/-!
# Comparing the restored lists

Exact restoration on the true order, a weak bound for competitors,
and strict decreases on changed upper ends imply the order comparison
needed by the selection rule.
-/

namespace Planar.Sweep.Local

open Finset Demand
variable {α : Type} [DecidableEq α] {P D F U V : Finset α} {v : α}
    {l : List α} {s : Bool} {δ : Refined} {p q r : List (Step α)}
    {M H : Model α Refined} {a b e : Step α}

lemma intersect_eq (h : a.1 ⊆ a.2) (hf : a.2 ⊆ F)
    (he : e = (a.1 ∩ F,a.2 ∩ F)) : e = a := by
  rw [he,inter_eq_left.mpr (h.trans hf),inter_eq_left.mpr hf]

lemma key_lower (hd : Disjoint D P) (hprot : Protected l v D) (hs : a.1 ⊆ a.2)
    (he : e = (a.1 ∩ F,a.2 ∩ F))
    (hf : Free P D v e) (hf' : Free P D v b)
    (hle : M.key e ≤ M.key a) (hlt : ¬ a.2 ⊆ F → M.key e < M.key a)
    (exactPrice : H.key (imageStep P D v b) = M.key b + δ)
    (lowerPrice : H.key (imageStep P D v e) ≤ M.key e + δ)
    (hc : (signed M l s).key a < (signed M l s).key b) :
    (signed H l s).key (imageStep P D v e) < (signed H l s).key (imageStep P D v b) := by
  change toLex (M.key a,siteCode l s a.1 a.2) < toLex (M.key b,siteCode l s b.1 b.2) at hc
  change toLex (H.key (imageStep P D v e),_) < toLex (H.key (imageStep P D v b),_)
  rw [Prod.Lex.toLex_lt_toLex] at hc ⊢
  rw [exactPrice]
  rcases hc with h | ⟨h,h₁⟩
  · exact .inl (lowerPrice.trans_lt (add_lt_add_left (hle.trans_lt h) _))
  change M.key a = M.key b at h
  by_cases hh : a.2 ⊆ F
  · have ee := intersect_eq hs hh he
    clear he
    subst e
    have hc' := (site_compare s hf hf' hd hprot).mpr h₁
    exact (Prod.Lex.toLex_lt_toLex).mp (lex_lt (lowerPrice.trans_eq (by rw [h])) hc')
  · exact .inl (lowerPrice.trans_lt (add_lt_add_left ((hlt hh).trans_eq h) _))

theorem restored (s : Bool) (hd : Disjoint D P) (hprot : Protected l v D)
    (hp : ∀ a ∈ p, Free P D v a ∧ a.2 ⊆ F ∧ H.key (imageStep P D v a) = M.key a + δ)
    (hq : ∀ a ∈ q, a.1 ⊆ a.2) (hc : Chopped M F q r)
    (hr : ∀ e ∈ r, Free P D v e ∧ H.key (imageStep P D v e) ≤ M.key e + δ) :
    Restored (signed M l s) (signed H l s) (imageStep P D v) p q
      (p.map (imageStep P D v)) (r.map (imageStep P D v)) where
  images := fun _ h => List.mem_map_of_mem h
  injective := fun a ha b hb => image_injective (hp a ha).1 (hp b hb).1
  covers := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    obtain ⟨a,ha,hae,hle,hlt⟩ := hc e he
    refine ⟨a,ha,?_⟩
    by_cases h : a ∈ p
    · exact .inl ⟨h,congrArg _ (intersect_eq (hq a ha) (hp a h).2.1 hae).symm⟩
    · exact .inr ⟨h,fun b hb => key_lower hd hprot (hq a ha) hae (hr e he).1 (hp b hb).1
        hle hlt (hp b hb).2.2 (hr e he).2⟩

lemma restore_mono {X Y : Finset α} (h : X ⊆ Y) : restore P D v X ⊆ restore P D v Y := by
  apply union_subset_union_left
  by_cases hx : v ∈ X
  · rw [if_pos hx,if_pos (h hx)]
    exact union_subset_union_left h
  · rw [if_neg hx]
    split
    · exact h.trans subset_union_left
    · exact h

lemma restore_lt (h : Free P D v e) (he : e.1 ⊂ e.2) :
    restore P D v e.1 ⊂ restore P D v e.2 := by
  refine ⟨restore_mono he.1,fun hs => he.2 ?_⟩
  have hh := sdiff_subset_sdiff hs (Subset.refl (P ∪ D))
  rw [remove_restored h.old h.hidden,
    remove_restored (h.old.mono_left h.inc) (h.hidden.mono_left h.inc)] at hh
  exact hh

lemma restore_passage {K J : Type} {L : Model α K} {R : Model α J}
    (hp : L.Passage U V p) (h : ∀ a ∈ p, Free P D v a)
    (perm : ∀ a ∈ p, R.permit (restore P D v a.2 \ restore P D v a.1)) :
    R.Passage (restore P D v U) (restore P D v V) (p.map (imageStep P D v)) := by
  induction hp with
  | nil => exact .nil _
  | cons hxy _ _ ih =>
    exact .cons (restore_lt (h _ List.mem_cons_self) hxy)
      (perm _ List.mem_cons_self)
      (ih (fun _ hm => h _ (.tail _ hm)) (fun _ hm => perm _ (.tail _ hm)))

end Planar.Sweep.Local
end

-- Planar.TreeLocalSubstitute
section
/-!
# Substitution of displaced sites by a seed

A normalized constant vector has no marked arguments. Its support is
still charged correctly, since all its sites move together. For other
vectors a marked argument has the bit of the seed after restoration.
-/

namespace Planar.Sweep.Local

open Finset Demand Held
variable {α : Type} [DecidableEq α] {D S P A X Y : Finset α} {v : α}

lemma split_image (D X Y : Finset α) (f : α → α) (h : ∀ x ∈ D, f x ∈ X ↔ x ∈ Y) :
    Split (D.image f) X ↔ Split D Y := by
  constructor
  · rintro ⟨⟨_,ha,hm⟩,_,hb,hn⟩
    obtain ⟨a,ha',rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hb
    exact ⟨⟨_,ha',(h a ha').mp hm⟩,_,hb',mt (h b hb').mpr hn⟩
  · rintro ⟨⟨a,ha,hm⟩,b,hb,hn⟩
    exact ⟨⟨_,mem_image_of_mem f ha,(h a ha).mpr hm⟩,
      _,mem_image_of_mem f hb,mt (h b hb).mp hn⟩

lemma split_replace (hv : v ∈ X) :
    Split (replace v (D ∩ S) D) X ↔ Split D (X ∪ S) := by
  apply split_image
  intro x hx
  by_cases hh : x ∈ S <;> simp [hx,hh,hv]

lemma split_replace_old (hv : v ∉ X) (hx : Disjoint X S) :
    Split (replace v (D ∩ S) D) X ↔ Split D X := by
  apply split_image
  intro x hd
  by_cases hh : x ∈ S
  · simp [hd,hh,hv,disjoint_left.mp hx.symm hh]
  · simp [hh]

lemma split_removed (hx : Disjoint X A) (hp : Disjoint D P) (v : α) :
    Split (replace v (if D ⊆ A then ∅ else D ∩ A) D) X ↔
      Split D (restore P A v X) := by
  rw [restore,split_add_disjoint hp]
  by_cases ha : D ⊆ A
  · rw [if_pos ha,replace_disjoint v (by simp)]
    have hn : ¬ Split D X := by
      rintro ⟨⟨a,hd,h⟩,_⟩
      exact disjoint_left.mp hx h (ha hd)
    split
    · have hna : ¬ Split D (X ∪ A) := by
        rintro ⟨_,a,hd,h⟩
        exact h (mem_union_right _ (ha hd))
      simp [hn,hna]
    · rfl
  · rw [if_neg ha]
    split
    · exact split_replace ‹_›
    · exact split_replace_old ‹_› hx

namespace Colors

variable {c : Colors α}

/-- In a true offer a selected seed accompanies all remaining sites of
G. Before then no site of G is selected. -/
structure FinalGroup (c : Colors α) (A : Finset α) (v : α) (X : Finset α) : Prop where
  future : Disjoint X c.T
  early : v ∉ X → Disjoint X c.G
  late : v ∈ X → c.G ⊆ X ∪ A

/-- Conditions for a true local step and for a projected rival step.
The rival must honor the prescribed last selection on tested demands. -/
structure HeldStep (c : Colors α) (A : Finset α) (v : α) (X Y : Finset α)
    (real : Prop) (D : Finset α) : Prop where
  displaced : A ⊆ c.G
  inc : X ⊆ Y
  old : Disjoint Y c.P
  removed : Disjoint Y A
  tested : v ∈ X → c.special D → Disjoint D c.T → D ⊆ restore c.P A v X
  lower : real → c.FinalGroup A v X
  upper : real → c.FinalGroup A v Y

variable {real : Prop}

lemma outside_O (ha : A ⊆ c.G) (D X : Finset α) (v : α) :
    miss (D ∩ c.L) (if v ∈ X then X ∪ A else X) = miss (D ∩ c.L) X := by
  split
  · exact miss_add_disjoint (c.lg.mono inter_subset_right ha) _
  · rfl

lemma unchanged (h : c.HeldStep A v X Y real D) (hp : Disjoint D c.P)
    (hs : ¬ c.special D) (hn : ¬ c.hidden D) :
    (c.held v A D).charge X Y =
      fee D (restore c.P A v X) (restore c.P A v Y) := by
  have hw : ¬ c.omega D := fun hh => hs (.inl hh)
  have ht : ¬ (c.tri D ∧ Disjoint D c.T) := fun hh => hs (.inr (.inl hh.1))
  have hf : ¬ (c.tri D ∨ c.flag D) := fun hh => hs (.inr hh)
  rw [held,if_neg hw,if_neg ht,if_neg hf,Atom.charge,marks,source,if_neg hn,empty_union]
  apply bit_eq.mpr
  rw [Pays,Pays,split_removed (h.removed.mono_left h.inc) hp,split_removed h.removed hp]

lemma hidden_cover (hh : c.hidden D) : D ⊆ c.U ∪ c.G := by
  intro x hx
  rcases mem_union.mp (c.noJ.mpr hh.2.1 hx) with hu | ho
  · exact mem_union_left _ hu
  · exact mem_union_right _ ((mem_union.mp ho).resolve_right (disjoint_left.mp hh.2.2.2 hx))

lemma hidden_miss_R (hh : c.hidden D) (hr : Disjoint D c.R) :
    D ⊆ c.P ∪ c.G := by
  intro x hx
  rcases mem_union.mp (hidden_cover hh hx) with hu | hg
  · exact mem_union_left _ ((mem_union.mp hu).resolve_right (disjoint_left.mp hr hx))
  · exact mem_union_right _ hg

lemma hidden_no_split (hh : c.hidden D) (hr : Disjoint D c.R)
    (hx : c.FinalGroup A v X) (hp : Disjoint X c.P) (ha : Disjoint X A) :
    ¬ Split (replace v (c.marks D A) D) X := by
  by_cases hv : v ∈ X
  · rw [marks,source,if_pos hh]
    split
    · rename_i h
      rw [replace_disjoint v (by simp)]
      rintro ⟨⟨x,hd,hm⟩,_⟩
      rcases mem_union.mp (h hd) with hu | ha'
      · exact disjoint_left.mp hp hm ((mem_union.mp hu).resolve_right (disjoint_left.mp hr hd))
      · exact disjoint_left.mp ha hm ha'
    · rw [split_replace hv]
      rintro ⟨_,x,hd,hm⟩
      rcases mem_union.mp (hidden_cover hh hd) with hu | hg
      · exact hm (mem_union_right _ (mem_union_left _ hu))
      · rcases mem_union.mp (hx.late hv hg) with hm' | ha
        · exact hm (mem_union_left _ hm')
        · exact hm (mem_union_right _ (mem_union_right _ ha))
  · rintro ⟨⟨x,hd,hm⟩,_⟩
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hd
    split at hm
    · exact hv hm
    · exact disjoint_left.mp (disjoint_union_right.mpr ⟨hp,hx.early hv⟩)
        hm (hidden_miss_R hh hr ha')

end Colors
end Planar.Sweep.Local
end

-- Planar.TreeLocalFar
section
/-!
# Far-shore credits for held offers

The tested special demands earn their last credit at the seed.
On an untested hidden demand, an unpaid credit forces a split in
the local mixed charge, even if some of the original sites vanished.
-/

namespace Planar.Sweep.Local

open Finset Demand Held

structure Agrees (real : Prop) (a b : ℤ) : Prop where
  le : a ≤ b
  eq : real → a = b

variable {α : Type} [DecidableEq α] {D S P A X Y : Finset α} {v : α}
    {real : Prop} {a b k : ℤ}

lemma Agrees.of_eq (he : a = b) : Agrees real a b := ⟨le_of_eq he,fun _ => he⟩
lemma Agrees.add (h : Agrees real a b) (k : ℤ) : Agrees real (k+a) (k+b) :=
  ⟨add_le_add_right h.le _,fun he => congrArg (k+·) (h.eq he)⟩

namespace Colors

variable {c : Colors α}

lemma miss_far_old (ho : ¬ Disjoint D c.O) :
    miss (D ∩ c.O) c.P = 1 := by
  obtain ⟨x,hd,hx⟩ := not_disjoint_iff.mp ho
  exact miss_one (fun hn => disjoint_left.mp c.po.symm hx (hn (mem_inter.mpr ⟨hd,hx⟩)))

lemma miss_far_real (h : c.HeldStep A v X Y real D) (hr : real)
    (ho : ¬ Disjoint D c.O) (hd : D ∩ c.O ⊆ S)
    (hs : v ∉ X ∨ ¬ Disjoint D c.T) :
    miss S (restore c.P A v X) = 1 := by
  apply miss_one
  intro hn
  have hh := hd.trans hn
  rcases hs with hx | ht
  · obtain ⟨x,hxD,hxO⟩ := not_disjoint_iff.mp ho
    have hhx := hh (mem_inter.mpr ⟨hxD,hxO⟩)
    rw [restore,if_neg hx] at hhx
    have hd' : Disjoint X c.O := disjoint_union_right.mpr
      ⟨(h.lower hr).early hx,(h.lower hr).future⟩
    exact disjoint_left.mp (disjoint_union_left.mpr ⟨hd',c.po⟩) hhx hxO
  · obtain ⟨x,hxD,hxT⟩ := not_disjoint_iff.mp ht
    have hhx := hh (mem_inter.mpr ⟨hxD,mem_union_right _ hxT⟩)
    have hd' : Disjoint (restore c.P A v X) c.T := by
      unfold restore
      apply disjoint_union_left.mpr
      refine ⟨?_,c.pt⟩
      split
      · exact disjoint_union_left.mpr ⟨(h.lower hr).future,c.gt.mono_left h.displaced⟩
      · exact (h.lower hr).future
    exact disjoint_left.mp hd' hhx hxT

lemma far_special (h : c.HeldStep A v X Y real D) (hs : c.special D)
    (ho : ¬ Disjoint D c.O) (hd : D ∩ c.O ⊆ S) (hS : S ⊆ D) :
    Agrees real (miss S (restore c.P A v X)) (1 - bit (v ∈ X ∧ Disjoint D c.T)) := by
  by_cases hh : v ∈ X ∧ Disjoint D c.T
  · have he := hS.trans (h.tested hh.1 hs hh.2)
    apply Agrees.of_eq
    simp [miss_zero he,bit,hh]
  · have hv : bit (v ∈ X ∧ Disjoint D c.T) = 0 := if_neg hh
    rw [hv,sub_zero]
    exact ⟨(bit_bounds _).2,fun hr => miss_far_real h hr ho hd (not_and_or.mp hh)⟩

lemma missing_split (hh : c.hidden D) (hv : v ∈ X)
    (hn : ¬ D ∩ c.O ⊆ restore c.P A v X) :
    Split (replace v (c.marks D A) D) X := by
  obtain ⟨x,hx,hm⟩ := not_subset.mp hn
  obtain ⟨hd,ho⟩ := mem_inter.mp hx
  rw [restore,if_pos hv] at hm
  have hn' : x ∉ X ∪ (c.U ∪ A) := by
    intro ht
    rcases mem_union.mp ht with h | h
    · exact hm (mem_union_left _ (mem_union_left _ h))
    rcases mem_union.mp h with h | h
    · exact disjoint_left.mp c.uo h ho
    · exact hm (mem_union_left _ (mem_union_right _ h))
  have hs : ¬ D ⊆ c.U ∪ A := fun h => hn' (mem_union_right _ (h hd))
  rw [marks,source,if_pos hh,if_neg hs,split_replace hv]
  obtain ⟨a,ha,hu⟩ := not_disjoint_iff.mp hh.1
  exact ⟨⟨a,ha,mem_union_right _ (mem_union_left _ hu)⟩,x,hd,hn'⟩

lemma far_hidden (h : c.HeldStep A v X Y real D) (hh : c.hidden D)
    (hr : Disjoint D c.R) :
    Agrees real (miss (D ∩ c.O) (restore c.P A v X))
      (fee (replace v (c.marks D A) D) X Y + (1 - bit (v ∈ X))) := by
  constructor
  · have hb : 0 ≤ fee (replace v (c.marks D A) D) X Y := (bit_bounds _).1
    have hm : miss (D ∩ c.O) (restore c.P A v X) ≤ 1 := (bit_bounds _).2
    by_cases hv : v ∈ X
    · rw [show bit (v ∈ X) = 1 from if_pos hv]
      by_cases hs : D ∩ c.O ⊆ restore c.P A v X
      · rw [miss_zero hs]; omega
      have hpaid : Pays (replace v (c.marks D A) D) X Y := .inl (missing_split hh hv hs)
      rw [show fee (replace v (c.marks D A) D) X Y = 1 from if_pos hpaid]
      omega
    · rw [show bit (v ∈ X) = 0 from if_neg hv]; omega
  · intro ht
    have hnp : ¬ Pays (replace v (c.marks D A) D) X Y :=
      not_or.mpr ⟨hidden_no_split hh hr (h.lower ht) (h.old.mono_left h.inc)
        (h.removed.mono_left h.inc),hidden_no_split hh hr (h.upper ht) h.old h.removed⟩
    rw [show fee (replace v (c.marks D A) D) X Y = 0 from if_neg hnp,zero_add]
    by_cases hv : v ∈ X
    · have hdone : D ∩ c.O ⊆ restore c.P A v X := by
        intro x hx
        obtain ⟨hd,ho⟩ := mem_inter.mp hx
        have hg := (mem_union.mp ho).resolve_right (disjoint_left.mp hh.2.2.2 hd)
        rw [restore,if_pos hv]
        exact mem_union_left _ ((h.lower ht).late hv hg)
      simp [miss_zero hdone,bit,hv]
    · rw [miss_far_real h ht (c.hidden_O hh) (Subset.refl _) (.inl hv)]
      simp [bit,hv]

lemma far_plain (h : c.HeldStep A v X Y real D) (ho : ¬ Disjoint D c.O)
    (hj : Disjoint D c.J) (hr : Disjoint D c.R) (hg : Disjoint D c.G) :
    Agrees real (miss (D ∩ c.O) (restore c.P A v X)) (fee D X Y + 1) := by
  constructor
  · exact le_add_of_nonneg_of_le (bit_bounds _).1 (bit_bounds _).2
  · intro ht
    have htt : ¬ Disjoint D c.T := fun hn => ho (disjoint_union_right.mpr ⟨hg,hn⟩)
    have hyd : Disjoint D Y := by
      apply disjoint_left.mpr
      intro x hx hy
      rcases c.colors x with hp | hr' | hj' | hg' | ht'
      · exact disjoint_left.mp h.old hy hp
      · exact disjoint_left.mp hr hx hr'
      · exact disjoint_left.mp hj hx hj'
      · exact disjoint_left.mp hg hx hg'
      · exact disjoint_left.mp (h.upper ht).future hy ht'
    rw [fee_disjoint (hyd.mono_right h.inc) hyd,zero_add]
    exact miss_far_real h ht ho (Subset.refl _) (.inr htt)

end Colors
end Planar.Sweep.Local
end

-- Planar.TreeLocalHeld
section
/-!
# Restored held steps

On any projected offer the proof charge, measured from the initial
position, is bounded by the local charge less the hidden credit. On
the true offer all these estimates are equalities.
-/

namespace Planar.Sweep.Local

open Finset Demand Held
variable {α : Type} [DecidableEq α] {D A X Y : Finset α} {v : α} {real : Prop}

namespace Colors

variable {c : Colors α}

lemma hidden_pure (hu : ¬ Disjoint D c.U) (ho : ¬ Disjoint D c.O)
    (hj : Disjoint D c.J) :
    c.hidden D ↔ Disjoint D c.T := by
  refine ⟨fun hh => hh.2.2.2,fun ht => ⟨hu,hj,?_,ht⟩⟩
  exact fun hg => ho (disjoint_union_right.mpr ⟨hg,ht⟩)

lemma held_slots (v : α) (A D X Y : Finset α) (hs : c.special D)
    (ho : ¬ Disjoint D c.O) (hj : Disjoint D c.J) :
    (c.held v A D).charge X Y = miss (D ∩ c.L) X - miss (D ∩ c.L) ∅ := by
  unfold held
  split
  · rw [Atom.charge,Full.hit_zero (by simp),zero_add]
  · rename_i hn
    have hr := not_not.mp (mt (c.omega_out ho hj).mpr hn)
    have hl : Disjoint D c.L := disjoint_union_right.mpr ⟨hr,hj⟩
    have ht : ¬ c.tri D := fun hh => hh.2.1 hj
    have hf := (hs.resolve_left hn).resolve_left ht
    rw [if_neg (fun h => ht h.1),if_pos (.inr hf),disjoint_iff_inter_eq_empty.mp hl]
    simp [Atom.charge,Full.hit,miss,bit]

lemma held_across (h : c.HeldStep A v X Y real D)
    (hu : ¬ Disjoint D c.U) (ho : ¬ Disjoint D c.O) (hj : Disjoint D c.J) :
    Agrees real (miss (D ∩ c.U) (restore c.P A v X) + miss (D ∩ c.O) (restore c.P A v X))
      ((c.held v A D).charge X Y - bit (v ∈ X ∧ c.hidden D) +
        (miss (D ∩ c.U) c.P + miss (D ∩ c.O) c.P)) := by
  have he : miss (D ∩ c.U) (restore c.P A v X) = miss (D ∩ c.L) X := by
    rw [restore,c.miss_U hj,outside_O h.displaced]
  have hb : bit (v ∈ X ∧ c.hidden D) = bit (v ∈ X ∧ Disjoint D c.T) :=
    bit_eq.mpr (and_congr_right (fun _ => hidden_pure hu ho hj))
  rw [he,c.old_U hj,miss_far_old ho,hb]
  by_cases hs : c.special D
  · rw [held_slots v A D X Y hs ho hj]
    have hc := (far_special h hs ho (Subset.refl _) inter_subset_left).add (miss (D ∩ c.L) X)
    convert hc using 1
    omega
  · obtain ⟨hw,hf⟩ := not_or.mp hs
    have hr := not_not.mp (mt (c.omega_out ho hj).mpr hw)
    have hl : Disjoint D c.L := disjoint_union_right.mpr ⟨hr,hj⟩
    rw [held,if_neg hw,if_neg (fun h => hf (.inl h.1)),if_neg hf,Atom.charge,
      disjoint_iff_inter_eq_empty.mp hl,miss_zero (empty_subset _),zero_add,
      miss_zero (empty_subset _),zero_add]
    by_cases ht : Disjoint D c.T
    · have hh := far_hidden h ((hidden_pure hu ho hj).mpr ht) hr
      have hb' : bit (v ∈ X ∧ Disjoint D c.T) = bit (v ∈ X) := bit_eq.mpr (and_iff_left ht)
      rw [hb']
      convert hh using 1
      omega
    · have hg : Disjoint D c.G := not_not.mp (fun hn => hf (.inr ⟨hu,hj,hn,ht⟩))
      have hh : ¬ c.hidden D := mt (hidden_pure hu ho hj).mp ht
      have hm : c.marks D A = ∅ := by
        rw [marks,source,if_neg hh,empty_union,disjoint_iff_inter_eq_empty.mp (hg.mono_right h.displaced)]
        simp
      have hb' : bit (v ∈ X ∧ Disjoint D c.T) = 0 := if_neg (fun h => ht h.2)
      rw [hm,replace_disjoint v (by simp),hb',sub_zero]
      exact far_plain h ho hj hr hg

lemma held_three (h : c.HeldStep A v X Y real D) (ht : c.tri D) :
    Agrees real (miss D (restore c.P A v X))
      ((c.held v A D).charge X Y - bit (v ∈ X ∧ c.hidden D) + miss D c.P) := by
  have hh : bit (v ∈ X ∧ c.hidden D) = 0 := if_neg (fun h => ht.2.1 h.2.2.1)
  have he : miss D c.P = 1 := miss_one (fun hn => ht.2.2 (c.po.mono_left hn))
  have hc := far_special h (.inr (.inl ht)) ht.2.2 inter_subset_left (Subset.refl _)
  rw [held,if_neg (c.tri_not_omega ht),hh,sub_zero,he]
  by_cases hd : Disjoint D c.T
  · rw [if_pos ⟨ht,hd⟩,Atom.seed_charge]
    have hb : bit (v ∈ X ∧ Disjoint D c.T) = bit (v ∈ X) := bit_eq.mpr (and_iff_left hd)
    rw [hb] at hc
    convert hc using 1
    omega
  · rw [if_neg (fun h => hd h.2),if_pos (.inl ht),Atom.charge,
      Full.hit_zero (by simp),miss_zero (empty_subset _),miss_zero (empty_subset _)]
    simpa [bit,hd] using hc

lemma held_near (h : c.HeldStep A v X Y real D) (hp : ¬ Disjoint D c.P)
    (ho : Disjoint D c.O) :
    fee D (restore c.P A v X) (restore c.P A v Y) =
      (c.held v A D).charge X Y + fee D c.P c.P := by
  have he : fee D (restore c.P A v X) (restore c.P A v Y) = miss (D ∩ c.L) X := by
    rw [fee_eq_miss (restore_mono h.inc)
      (fun hh => hp (disjoint_union_right.mp hh).2),
      restore,miss_restored (c.noO.mpr ho) c.pl,outside_O h.displaced]
  rw [he,c.near_old hp ho,held]
  split
  · rw [Atom.charge,Full.hit_zero (by simp)]
    omega
  · rename_i hn
    have hl := not_not.mp (fun h => hn ((c.omega_without_O ho).mpr ⟨hp,h⟩))
    have ht : ¬ c.tri D := fun hh => hh.2.2 ho
    have hf : ¬ c.flag D := fun hh => c.flag_O hh ho
    have hh : ¬ c.hidden D := fun hh => c.hidden_O hh ho
    have hm : c.marks D A = ∅ := by
      have hda := (disjoint_union_right.mp ho).1.mono_right h.displaced
      rw [marks,source,if_neg hh,empty_union,disjoint_iff_inter_eq_empty.mp hda]
      simp
    rw [if_neg (fun h => ht h.1),if_neg (not_or.mpr ⟨ht,hf⟩),
      Atom.charge,hm,replace_disjoint v (by simp),c.outside_step h.inc h.old hp hl,
      disjoint_iff_inter_eq_empty.mp hl,disjoint_iff_inter_eq_empty.mp ho]
    simp [miss,Full.hit,bit]

theorem held_compare (h : c.HeldStep A v X Y real D) :
    Agrees real (heldFee c.U c.O D (restore c.P A v X) (restore c.P A v Y))
      ((c.held v A D).charge X Y - bit (v ∈ X ∧ c.hidden D) + heldFee c.U c.O D c.P c.P) := by
  unfold heldFee
  split
  · rename_i hh
    have hn : ¬ c.hidden D := fun he => hh.elim he.1 (c.hidden_O he)
    have hb : bit (v ∈ X ∧ c.hidden D) = 0 := if_neg (fun h => hn h.2)
    rw [hb,sub_zero]
    apply Agrees.of_eq
    by_cases hp : Disjoint D c.P
    · have hs : ¬ c.special D := by
        intro hs
        have ho := hh.resolve_left (c.special_U hs)
        rcases hs with hw | ht | hf
        · exact ((c.omega_without_O ho).mp hw).1 hp
        · exact ht.2.2 ho
        · exact c.flag_O hf ho
      rw [unchanged h hp hs hn,fee_disjoint hp hp,add_zero]
    · exact held_near h hp (hh.resolve_left (fun hu => hp (disjoint_union_right.mp hu).1))
  · rename_i hh
    obtain ⟨hu,ho⟩ := not_or.mp hh
    simp only [c.noJ]
    split
    · exact held_across h hu ho ‹_›
    · exact held_three h ⟨hu,‹_›,ho⟩

end Colors
end Planar.Sweep.Local
end

-- Planar.TreeLocalAggregate
section
/-!
# Weighted local prices and the common credit

The same aggregation covers repeated ordinary edges, repeated charged
rims and empty supports. The weighted hidden credit is exactly the
oscillation objective on the initial hidden vector.
-/

namespace Planar.Sweep.Local

open Finset Demand Incidence

variable {α ι : Type} [DecidableEq α] [Fintype ι]
    {d : ι → Finset α} {w : ι → Refined} {ds : Charges α} {es : Edges α}
    {X Y A D : Finset α} {v : α} {c : Colors α} {real : Prop}

/-- Expansion by occurrence, with the original relative weights. -/
structure Expansion (ds : Charges α) (es : Edges α) (d : ι → Finset α)
    (w : ι → Refined) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  eval : ∀ f, Held.eval ds es f = total w (fun i => f (d i))

lemma total_sub (w : ι → Refined) (f g : ι → ℤ) :
    total w (fun i => f i - g i) = total w f - total w g := by
  simp only [total,sub_eq_add_neg,add_zsmul,neg_zsmul,sum_add_distrib,sum_neg_distrib]

omit [DecidableEq α] in
lemma nonnegative (hw : ∀ i, 0 ≤ w i) (d : ι → Finset α) (a : ι → α → ℤ) :
    0 ≤ phi d w a :=
  sum_nonneg (fun i _ => zsmul_nonneg (hw i) (osc_nonneg ..))

namespace Colors

def alpha (c : Colors α) (d : ι → Finset α) : ι → α → ℤ :=
  fun i => ind (c.source (d i))

def shifted (c : Colors α) (d : ι → Finset α) (A : Finset α) : ι → α → ℤ :=
  fun i => ind (c.marks (d i) A)

def rho (c : Colors α) (d : ι → Finset α) (w : ι → Refined) := phi d w (c.alpha d)

def credit (c : Colors α) (d : ι → Finset α) (w : ι → Refined) (A : Finset α) :=
  phi d w (c.shifted d A)

def fullPrice (c : Colors α) (d : ι → Finset α) (v : α) : Price α ι :=
  ⟨fun i => c.full (d i),v,0⟩

def heldPrice (c : Colors α) (d : ι → Finset α) (w : ι → Refined)
    (v : α) (A : Finset α) : Price α ι :=
  ⟨fun i => c.held v A (d i),v,c.credit d w A⟩

lemma alpha_osc (c : Colors α) (D : Finset α) :
    osc D (ind (c.source D)) = bit (c.hidden D) := by
  rw [osc_ind,source]
  split
  · rename_i hh
    have hu : Split D c.U := by
      obtain ⟨x,hd,hg⟩ := not_disjoint_iff.mp hh.2.2.1
      exact ⟨not_disjoint_iff.mp hh.1,x,hd,disjoint_left.mp c.ug.symm hg⟩
    simp [fee,bit,hh,Pays,hu]
  · rename_i hh
    rw [Held.fee_disjoint (by simp) (by simp)]
    simp [bit,hh]

lemma rho_bits (c : Colors α) (d : ι → Finset α) (w : ι → Refined) :
    c.rho d w = total w (fun i => bit (c.hidden (d i))) :=
  total_eq (fun i => c.alpha_osc (d i))

lemma rho_weight (c : Colors α) (d : ι → Finset α) (w : ι → Refined)
    (v : α) (X : Finset α) :
    total w (fun i => bit (v ∈ X ∧ c.hidden (d i))) =
      if v ∈ X then c.rho d w else 0 := by
  by_cases hv : v ∈ X
  · rw [if_pos hv,rho_bits]
    exact total_eq (fun _ => bit_eq.mpr (and_iff_right hv))
  · simp [total,bit,hv]

lemma source_disjoint (ha : A ⊆ c.G) (D : Finset α) : Disjoint (c.source D) A := by
  unfold source
  split
  · exact c.ug.mono_right ha
  · simp

omit [Fintype ι] in
lemma normalized (c : Colors α) (d : ι → Finset α) (ha : A ⊆ c.G) :
    Equivalent d (c.shifted d A) (c.alpha d + lift (ind A)) := by
  intro i x hx y hy
  let S := c.source (d i)
  have he (z : α) : ind (S ∪ A) z = ind S z + ind A z := by
    by_cases hz : z ∈ S
    · have hza := disjoint_left.mp (source_disjoint ha (d i)) hz
      simp [ind,bit,hz,hza]
    · simp [ind,bit,hz]
  change ind (c.marks (d i) A) x - ind (c.marks (d i) A) y =
    (ind S x + ind A x) - (ind S y + ind A y)
  rw [← he,← he,marks]
  split
  · rename_i h
    change d i ⊆ S ∪ A at h
    simp [ind,bit,h hx,h hy]
  · simp only [ind,bit,mem_inter,hx,hy,true_and,S]

lemma credit_eq (d : ι → Finset α) (w : ι → Refined) (ha : A ⊆ c.G) :
    c.credit d w A = phi d w (c.alpha d + lift (ind A)) :=
  (c.normalized d ha).phi_eq w

lemma credit_empty (c : Colors α) (d : ι → Finset α) (w : ι → Refined) :
    c.credit d w ∅ = c.rho d w := by
  rw [credit_eq d w (empty_subset _)]
  have he : (lift (ind (∅ : Finset α)) : ι → α → ℤ) = 0 := by
    funext i x
    simp [lift,ind,bit]
  rw [he,add_zero]
  rfl

variable (h : Expansion ds es d w)
include h

theorem full_step (c : Colors α) (p : Finset α → Prop) (v : α)
    (hi : X ⊆ Y) (hy : Disjoint Y c.P) :
    (Full.model ds es p c.U c.O).step (X ∪ c.P) (Y ∪ c.P) =
      ((c.fullPrice d v).model w p).step X Y + (Full.model ds es p c.U c.O).price c.P := by
  simp only [Price.step,fullPrice,ite_self,sub_zero,Full.model,Model.price,h.eval]
  rw [← total_add]
  exact total_eq (fun i => c.exact_full (d i) hi hy)

theorem held_step (p : Finset α → Prop) (hs : ∀ i, c.HeldStep A v X Y real (d i)) :
    let a := (Held.model ds es p c.U c.O).step (restore c.P A v X) (restore c.P A v Y)
    let b := total w (fun i => (c.held v A (d i)).charge X Y) -
        (if v ∈ X then c.rho d w else 0) + (Held.model ds es p c.U c.O).price c.P
    a ≤ b ∧ (real → a = b) := by
  dsimp only [Held.model,Model.price]
  rw [h.eval,h.eval,← rho_weight,← total_sub,← total_add]
  exact ⟨total_mono h.nonneg (fun i => (held_compare (hs i)).le),
    fun he => total_eq (fun i => (held_compare (hs i)).eq he)⟩

theorem held_le (p : Finset α → Prop) (hs : ∀ i, c.HeldStep A v X Y real (d i))
    (hc : c.credit d w A ≤ c.rho d w) :
    (Held.model ds es p c.U c.O).step (restore c.P A v X) (restore c.P A v Y) ≤
      ((c.heldPrice d w v A).model w p).step X Y +
      (Held.model ds es p c.U c.O).price c.P := by
  refine (held_step h p hs).1.trans ?_
  rw [Price.step]
  apply add_le_add_left
  apply sub_le_sub_left
  change (if v ∈ X then c.credit d w A else 0) ≤ if v ∈ X then c.rho d w else 0
  split <;> first | exact hc | exact le_rfl

theorem held_eq (p : Finset α → Prop) (hs : ∀ i, c.HeldStep A v X Y True (d i)) (hv : v ∉ X) :
    (Held.model ds es p c.U c.O).step (restore c.P A v X) (restore c.P A v Y) =
      ((c.heldPrice d w v A).model w p).step X Y +
      (Held.model ds es p c.U c.O).price c.P := by
  rw [(held_step h p hs).2 trivial,Price.step]
  simp only [heldPrice,hv,↓reduceIte]

end Colors
end Planar.Sweep.Local
end

-- Planar.TreeLocalIncrement
section
/-!
# Comparing increments one demand at a time

At any hypothetical base containing the seed the common credit
cancels from both sides. A full offer has zero credit.
-/

namespace Planar.Sweep.Local

open Finset Demand Held
variable {α ι : Type} [DecidableEq α] {D S P A B L T X Y : Finset α} {v : α}

/-- Local increments at B dominate ordinary increments at T. -/
def Increment (a : Atom α) (D B T X Y : Finset α) :=
  fee D (X ∪ T) (Y ∪ T) + a.charge B B ≤ a.charge (X ∪ B) (Y ∪ B) + fee D T T

lemma fee_nonpos (hi : X ⊆ Y) (ht : ¬ Disjoint D T) :
    fee D (X ∪ T) (Y ∪ T) ≤ fee D T T := by
  rw [fee_eq_miss (union_subset_union_left hi)
      (fun hh => ht (disjoint_union_right.mp hh).2),
    fee_eq_miss Subset.rfl ht]
  exact miss_anti _ subset_union_right

lemma mixed_stationary (D B : Finset α) (hi : X ⊆ Y) (hy : Disjoint D Y) :
    fee D (X ∪ B) (Y ∪ B) = fee D B B := by
  rw [union_comm X,union_comm Y,fee_add_disjoint (hy.mono_right hi) hy]

lemma mixed_inside (hd : D ⊆ B) (X Y : Finset α) :
    fee D (X ∪ B) (Y ∪ B) = fee D B B := by
  have he {L W : Finset α} (hl : D ⊆ L) (hw : D ⊆ W) : fee D L W = 0 := by
    have hn : ¬ Pays D L W := by
      rintro (hs | hs)
      · obtain ⟨x,hx,h⟩ := hs.2
        exact h (hl hx)
      · obtain ⟨x,hx,h⟩ := hs.2
        exact h (hw hx)
    exact if_neg hn
  rw [he (hd.trans subset_union_right) (hd.trans subset_union_right),he hd hd]

lemma mixed_same (hb : T ⊆ B) (hd : Disjoint D (B \ T)) (X Y : Finset α) :
    Increment (.mixed D) D B T X Y := by
  have he : T ∪ (B \ T) = B := by rw [union_comm,sdiff_union_of_subset hb]
  have hx : fee D (X ∪ B) (Y ∪ B) = fee D (X ∪ T) (Y ∪ T) := by
    conv_lhs => rw [← he,← union_assoc,← union_assoc]
    exact fee_add_disjoint hd hd _ _
  have hs : fee D B B = fee D T T := by
    conv_lhs => rw [← he]
    exact fee_add_disjoint hd hd _ _
  simp only [Increment,Atom.charge,hx,hs,le_refl]

lemma slots_mono (H : Finset α) (hk : S ⊆ B) (X Y : Finset α) :
    (Atom.slots H S).charge B B ≤ (Atom.slots H S).charge (X ∪ B) (Y ∪ B) := by
  rw [Atom.charge,Atom.charge,miss_zero hk,miss_zero (hk.trans subset_union_right)]
  exact sub_le_sub (add_le_add_left (Full.hit_mono H subset_union_right) _)
    (le_refl _)

lemma slots_inc (H : Finset α) (hk : S ⊆ B)
    (hp : fee D (X ∪ T) (Y ∪ T) ≤ fee D T T) :
    Increment (.slots H S) D B T X Y := by
  unfold Increment
  rw [add_comm]
  exact add_le_add (slots_mono H hk X Y) hp

lemma mixed_slots (D B X Y : Finset α) :
    Increment (.mixed D) D B B X Y := by simp [Increment,Atom.charge]

lemma replaced_inc (h : S ⊆ B) (hv : v ∈ B) (D X Y : Finset α) :
    Increment (.mixed (replace v S D)) D B B X Y := by
  have he (W : Finset α) (hw : B ⊆ W) : Split (replace v S D) W ↔ Split D W := by
    apply split_image
    intro x _
    by_cases hx : x ∈ S
    · simp [hx,hw hv,hw (h hx)]
    · simp [hx]
  simp only [Increment,Atom.charge,fee,Pays,he _ (Subset.refl _),he _ subset_union_right,le_refl]

variable [Fintype ι] {d : ι → Finset α} {w : ι → Refined}
    {ds : Charges α} {es : Edges α}

lemma embedded (ex : Expansion ds es d w) (a : Price α ι) (p : Finset α → Prop)
    (hc : a.seed ∈ B ∨ a.credit = 0)
    (hs : ∀ i, ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ L → Increment (a.atom i) (d i) B T X Y) :
    Dominates (a.model w p) (refined ds es p) B T L := by
  intro X Y hi hy
  have hc' : (if a.seed ∈ X ∪ B then a.credit else 0) = if a.seed ∈ B then a.credit else 0 :=
    hc.elim (fun h => by simp [h]) (fun h => by simp [h])
  rw [Model.price,Model.price,Price.step,Price.step,hc',
    Held.refined_eval,Held.refined_eval,ex.eval,ex.eval,
    ← add_sub_assoc,sub_add_eq_add_sub]
  exact sub_le_sub (total_pair ex.nonneg (fun i => hs i hi hy)) (le_refl _)

end Planar.Sweep.Local
end

-- Planar.TreeLocalExterior
section
/-!
# Projection away from the exterior

Every special demand already meets the active domain. For an
ordinary demand, replacing arguments within it by the seed leaves
increments unchanged. A replacement from the old shore makes the
entire demand internal instead.
-/

namespace Planar.Sweep.Local.Colors

open Finset Demand
variable {α ι : Type} [DecidableEq α] {D S P A B L T X Y : Finset α}
    {v : α} {c : Colors α}

lemma omega_meets (h : c.omega D) (hl : c.L ⊆ B) : ¬ Disjoint D B :=
  fun hd => h.2.1 (hd.mono_right hl)

lemma tri_meets (h : c.tri D) (hl : c.L ⊆ B) : ¬ Disjoint D B :=
  fun hd => h.2.1 (hd.mono_right (Subset.trans subset_union_right hl))

lemma special_meets (h : c.special D) (hl : c.L ⊆ B) (hg : c.G ⊆ B) : ¬ Disjoint D B := by
  rcases h with hw | ht | hf
  · exact omega_meets hw hl
  · exact tri_meets ht hl
  · exact fun hd => hf.2.2.1 (hd.mono_right hg)

lemma exterior_full (hl : c.L ⊆ B) (D : Finset α) (hi : X ⊆ Y) :
    Increment (c.full D) D B B X Y := by
  unfold full
  split
  · rename_i hw
    exact slots_inc _ (Subset.trans inter_subset_right hl) (fee_nonpos hi (omega_meets hw hl))
  split
  · rename_i ht
    exact slots_inc _ (empty_subset _) (fee_nonpos hi (tri_meets ht hl))
  · exact mixed_slots ..

lemma exterior_mixed (ha : A ⊆ c.G) (hg : c.G ⊆ B)
    (hv : v ∈ c.G) (D : Finset α) (hi : X ⊆ Y) :
    Increment (.mixed (replace v (c.marks D A) D)) D B B X Y := by
  by_cases hh : c.hidden D
  · rw [marks,source,if_pos hh]
    split
    · exact replaced_inc (empty_subset _) (hg hv) ..
    have hs : replace v (D ∩ (c.U ∪ A)) D ⊆ B := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      split
      · exact hg hv
      · rename_i hn
        exact hg ((mem_union.mp (hidden_cover hh hy)).resolve_left
          (fun hu => hn (mem_inter.mpr ⟨hy,mem_union_left _ hu⟩)))
    have hd : ¬ Disjoint D B := fun h => hh.2.2.1 (h.mono_right hg)
    rw [Increment,Atom.charge,Atom.charge,mixed_inside hs,add_comm]
    exact add_le_add le_rfl (fee_nonpos hi hd)
  · apply replaced_inc _ (hg hv)
    rw [marks,source,if_neg hh,empty_union]
    split
    · exact empty_subset _
    · exact inter_subset_right.trans (ha.trans hg)

lemma exterior_held (ha : A ⊆ c.G) (hl : c.L ⊆ B) (hg : c.G ⊆ B)
    (hv : v ∈ c.G) (D : Finset α) (hi : X ⊆ Y) :
    Increment (c.held v A D) D B B X Y := by
  unfold held
  split
  · rename_i hw
    exact slots_inc _ (Subset.trans inter_subset_right hl) (fee_nonpos hi (omega_meets hw hl))
  split
  · rename_i ht
    exact slots_inc _ (singleton_subset_iff.mpr (hg hv)) (fee_nonpos hi (tri_meets ht.1 hl))
  split
  · rename_i ht
    exact slots_inc _ (empty_subset _) (fee_nonpos hi (special_meets (.inr ht) hl hg))
  · exact exterior_mixed ha hg hv D hi

variable [Fintype ι] {d : ι → Finset α} {w : ι → Refined}
    {ds : Charges α} {es : Edges α}

theorem full_exterior (ex : Expansion ds es d w) (p : Finset α → Prop)
    (v : α) (hl : c.L ⊆ B) (L : Finset α) :
    Dominates ((c.fullPrice d v).model w p) (refined ds es p) B B L :=
  embedded ex _ _ (.inr rfl) (fun i _ _ hi _ => exterior_full hl (d i) hi)

theorem held_exterior (ex : Expansion ds es d w) (p : Finset α → Prop)
    (hv : v ∈ c.G) (ha : A ⊆ c.G) (hl : c.L ⊆ B) (hg : c.G ⊆ B) (L : Finset α) :
    Dominates ((c.heldPrice d w v A).model w p) (refined ds es p) B B L :=
  embedded ex _ _ (.inl (hg hv)) (fun i _ _ hi _ => exterior_held ha hl hg hv (d i) hi)

end Planar.Sweep.Local.Colors
end

-- Planar.FilterSlit
section
/-!
# Slit prices for a rival family
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α ι : Type} [DecidableEq α] {M F H : Model α Refined}
    {L N P Q S T U W O X Y Z A B J D R G : Finset α} {q : Refined} {c : Colors α}
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {i : ι} {a : Atom α} {t : Bool}

open scoped Classical
variable {b : Boundary ι α} {E : Finset ι} {ρ : ι → Bool} {v : α}

def slitAtom (D : Finset α) (skip : Bool) (slot : Option (Finset α × Finset α)) (t : Bool) :
    Atom α :=
  if skip then .slots ∅ ∅ else
  match slot with
  | none => .mixed D
  | some (H,K) => if t then .slots H K else .slots K H

noncomputable def slit (d : ι → Finset α) (b : Boundary ι α)
    (E : Finset ι) (ρ : ι → Bool) (v : α) : Price α ι :=
  ⟨fun i => slitAtom (d i) (decide (i ∈ E)) (b i).2 (ρ i),v,0⟩

inductive SlitRule (c : Colors α) (D : Finset α) : Atom α → Prop
  | plain : SlitRule c D (.mixed D)
  | skip : c.omega D ∨ c.tri D → SlitRule c D (.slots ∅ ∅)
  | forward : c.omega D → SlitRule c D (.slots (D ∩ (c.P ∪ c.O)) (D ∩ c.L))
  | backward : c.omega D → SlitRule c D (.slots (D ∩ c.L) (D ∩ (c.P ∪ c.O)))

theorem slit_rule (h : ∀ i ∈ E, c.omega (d i) ∨ c.tri (d i)) (i : ι) :
    SlitRule c (d i) ((slit d (c.boundary d) E ρ v).atom i) := by
  by_cases he : i ∈ E
  · simpa only [slit,slitAtom,decide_eq_true he,if_true] using
      SlitRule.skip (c := c) (h i he)
  by_cases hw : c.omega (d i)
  · simp only [slit,slitAtom,decide_eq_false he,Bool.false_eq_true,if_false,c.slot d i hw]
    split
    · exact .forward hw
    exact .backward hw
  simpa only [slit,slitAtom,decide_eq_false he,Bool.false_eq_true,if_false,c.unmarked d i hw]
    using SlitRule.plain (c := c) (D := d i)

theorem slit_step [Fintype ι] (X Y : Finset α) :
    ((slit d b E ρ v).model w perm).step X Y =
      total w (fun i => ((slit d b E ρ v).atom i).charge X Y) := by
  rw [Price.step]
  split <;> simp [slit]

end Planar.Sweep.Local
end

-- Planar.FilterGuess
section
/-!
# A polynomial range of pivot comparisons
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α ι : Type} [DecidableEq α] {M F H : Model α Refined}
    {L N P Q S T U W O X Y Z A B J D R G : Finset α} {q : Refined} {c : Colors α}
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {i : ι} {a : Atom α} {t : Bool}
open Incidence
variable [DecidableEq ι] {ord fac : List ι} {f g : ι → ℤ} {n : ℕ}
    {b : Boundary ι α} {E : Finset ι} {ρ : ι → Bool} {v : α}

structure Guess (ι : Type) where
  primary : ℤ
  mark : ι
  positive : Bool

def Guess.threshold (z : Guess ι) (ord : List ι) : Refined :=
  toLex (z.primary,place 16 ord (pulse z.mark z.positive))

def Guess.limit (ord fac : List ι) (n : ℕ) := n * (4 * ord.length) + 4 * fac.length

def Guess.Valid (z : Guess ι) (ord fac : List ι) (n : ℕ) :=
  z.mark ∈ ord ∧ z.primary.natAbs ≤ Guess.limit ord fac n

structure Guess.Exact (z : Guess ι) (ord fac : List ι) (n : ℕ) (q : Refined) : Prop where
  valid : z.Valid ord fac n
  cmp : ∀ g : ι → ℤ, (∀ j ∈ ord, -4 ≤ g j ∧ g j ≤ 4) → g z.mark = 0 →
    code ord fac n g ≠ q ∧ (code ord fac n g < z.threshold ord ↔ code ord fac n g < q)

omit [DecidableEq ι] in
lemma total_bounds (hf : ∀ i, -4 ≤ f i ∧ f i ≤ 4) (l : List ι) :
    -(4 * (l.length : ℤ)) ≤ Incidence.total l f ∧ Incidence.total l f ≤ 4 * l.length := by
  induction l with
  | nil => simp [Incidence.total]
  | cons i l ih =>
    have hh := hf i
    simp only [Incidence.total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

omit [DecidableEq ι] in
lemma limit_range (hf : ∀ i, -4 ≤ f i ∧ f i ≤ 4) :
    (ofLex (code ord fac n f)).1.natAbs ≤ Guess.limit ord fac n := by
  have ha := total_bounds hf ord
  have hb := total_bounds hf fac
  have hl := mul_le_mul_of_nonneg_left ha.1 (Int.natCast_nonneg n)
  have hr := mul_le_mul_of_nonneg_left ha.2 (Int.natCast_nonneg n)
  rw [mul_neg] at hl
  change ((n : ℤ) * Incidence.total ord f + Incidence.total fac f).natAbs ≤
    n * (4 * ord.length) + 4 * fac.length
  have hh : ((n * (4 * ord.length) : ℕ) : ℤ) = (n : ℤ) * (4 * ord.length) := by simp
  omega

theorem exact_pivot (hf : ∀ i, -4 ≤ f i ∧ f i ≤ 4)
    (hz : (ofLex (code ord fac n f)).2 ≠ 0) :
    ∃ z, Guess.Exact z ord fac n (code ord fac n f) := by
  obtain ⟨i,hi,t,ht⟩ := choose_pivot (ord := ord) (f := f) (fun j _ => hf j) hz
  let c := (ofLex (code ord fac n f)).1
  refine ⟨⟨c,i,t⟩,⟨hi,limit_range hf⟩,?_⟩
  intro g hg he
  obtain ⟨hn,_,hc⟩ := ht g hg he
  refine ⟨fun h => hn (congrArg (fun z : Refined => (ofLex z).2) h),?_⟩
  change toLex ((ofLex (code ord fac n g)).1,place 16 ord g) < toLex (c,place 16 ord (pulse i t)) ↔
    toLex ((ofLex (code ord fac n g)).1,place 16 ord g) < toLex (c,place 16 ord f)
  simp only [Prod.Lex.toLex_lt_toLex,hc]

end Planar.Sweep.Local
end

-- Planar.FilterExterior
section
/-!
# Restricting the slit gain to the free domain
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α ι : Type} [DecidableEq α] {M F H : Model α Refined}
    {L N P Q S T U W O X Y Z A B J D R G : Finset α} {q : Refined} {c : Colors α}
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {i : ι} {a : Atom α} {t : Bool}
open Held Full
variable {b : Boundary ι α} {E : Finset ι} {ρ : ι → Bool} {v : α}

lemma Colors.demand_cover (c : Colors α) (D : Finset α) : D ⊆ (c.P ∪ c.O) ∪ c.L := by
  intro x _
  rcases c.sides x with h|h|h
  · exact mem_union_left _ (mem_union_left _ h)
  · exact mem_union_right _ h
  exact mem_union_left _ (mem_union_right _ h)

lemma Colors.miss_old (D : Finset α) (hl : c.L ⊆ B) :
    miss D B = miss (D ∩ (c.P ∪ c.O)) B := by
  apply bit_eq.mpr
  apply not_congr
  rw [cover_subset (c.demand_cover D),and_iff_left (inter_subset_right.trans hl)]

theorem SlitRule.exterior (h : SlitRule c D a) (hl : c.L ⊆ B) (hi : X ⊆ Y) :
    Increment a D B B X Y := by
  cases h with
  | plain => exact mixed_slots ..
  | skip he =>
    exact slots_inc _ (empty_subset _) (fee_nonpos hi
      (he.elim (fun h => Colors.omega_meets h hl) (fun h => Colors.tri_meets h hl)))
  | forward he =>
    exact slots_inc _ (inter_subset_right.trans hl) (fee_nonpos hi (Colors.omega_meets he hl))
  | backward he =>
    have ht := Colors.omega_meets he hl
    have hi' : X ∪ B ⊆ Y ∪ B := union_subset_union_left hi
    have hm := hit_mono (D ∩ c.L) (show B ⊆ Y ∪ B from subset_union_right)
    rw [Increment,fee_eq_miss hi' (fun h => ht (h.mono_right subset_union_right)),
      fee_eq_miss Subset.rfl ht,Colors.miss_old D hl,
      Colors.miss_old D (hl.trans subset_union_right),Atom.charge,Atom.charge]
    omega

theorem slit_exterior [Fintype ι] (ex : Expansion ds es d w)
    (h : ∀ i ∈ E, c.omega (d i) ∨ c.tri (d i)) (hl : c.L ⊆ B) :
    Dominates ((slit d (c.boundary d) E ρ v).model w perm) (refined ds es perm) B B L :=
  embedded ex _ _ (.inr rfl) (fun i _ _ hi _ => (slit_rule h i).exterior hl hi)

end Planar.Sweep.Local
end

-- Planar.FilterClip
section
/-!
# Clipping a gain against a weak barrier
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α ι : Type} [DecidableEq α] {M F H : Model α Refined}
    {L N P Q S T U W O X Y Z A B J D R G : Finset α} {q : Refined} {c : Colors α}
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {i : ι} {a : Atom α} {t : Bool}

theorem Dominates.gain (hd : Dominates M H B T L)
    (hg : M.Gain (M.relative S q) S N) (hm : M.Laws) (hh : H.Laws)
    (hp : M.permit = H.permit) (hn : N \ B ⊆ L) (hs : S ⊆ B)
    (hc : Disjoint L T) (hf : H.Fixed (H.relative T q) T (L ∪ T)) :
    M.Gain (M.relative S q) S (N ∩ B) := by
  refine hg.clip (A := H.extraModel T) hm
    ⟨hs,extraModel_price_empty,?_,?_,?_⟩
  · intro X Y _ _ _ he
    rw [hp] at he
    exact hh.hered (diff_move_subset X Y B) he
  · intro X Y _ hi hy
    have hi' : X \ B ⊆ Y \ B := fun _ hx =>
      mem_sdiff.mpr ⟨hi (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    have hy' : Y \ B ⊆ L := Subset.trans (fun _ hx =>
      mem_sdiff.mpr ⟨hy (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩) hn
    have hle := hd hi' hy'
    simp only [sdiff_union_self_eq_union] at hle
    rw [Model.extraModel,sub_add_eq_add_sub,sub_le_iff_le_add]
    exact hle
  · have hx' := (hf.comparison hh (empty_subset T)).fixed
    exact hx'.restrict (fun _ hx => mem_sdiff.mpr ⟨hn hx,disjoint_left.mp hc (hn hx)⟩)

theorem Dominates.clip_empty (hd : Dominates M H B T L)
    (hg : M.Gain (· < q) ∅ N) (hz : M.price ∅ = 0) (hm : M.Laws) (hh : H.Laws)
    (hp : M.permit = H.permit) (hn : N \ B ⊆ L)
    (hc : Disjoint L T) (hf : H.Fixed (H.relative T q) T (L ∪ T)) :
    M.Gain (· < q) ∅ (N ∩ B) := by
  have he : M.relative ∅ q = (· < q) := by funext x; simp [relative,hz]
  rw [← he] at hg ⊢
  exact hd.gain hg hm hh hp hn (empty_subset _) hc hf

theorem Dominates.join (hl : F.Laws) (hb : B ⊆ T) (hd : Disjoint L T) :
    Dominates F F B T L := by
  intro X Y hi hy
  have hf := hl.join (show X ∪ B ⊆ Y ∪ B from union_subset_union_left hi) T
  have hv : (X ∪ B) ∩ T = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨h,h'⟩ := mem_inter.mp hx
      exact (mem_union.mp h).resolve_left (fun h => disjoint_left.mp hd (hy (hi h)) h')
    exact fun hx => mem_inter.mpr ⟨mem_union_right _ hx,hb hx⟩
  rw [hv,union_assoc,union_assoc,union_eq_right.mpr hb] at hf
  exact hf

end Planar.Sweep.Local
end

-- Planar.FilterDelete
section
/-!
# Blocking a gain in the deletion model
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α ι : Type} [DecidableEq α] {M F H : Model α Refined}
    {L N P Q S T U W O X Y Z A B J D R G : Finset α} {q : Refined} {c : Colors α}
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {i : ι} {a : Atom α} {t : Bool}
variable [Fintype α]

theorem deletion_fixed (hl : F.Laws) (hd : D ⊆ Lᶜ) (hx : L ⊆ X) (hp : X ⊆ P)
    (ho : Disjoint P O)
    (ha : F.Fixed (F.relative Xᶜ q) Xᶜ Lᶜ)
    (ht : F.Fixed (F.relative (child O P) q) (child O P) (child O X)) :
    F.Fixed (F.relative (child O P) q) (child O P) ((D ∩ P) ∪ child O P) := by
  intro hg
  have hs : child O P ⊆ child O X := compl_subset_compl.mpr (union_subset_union_left hp)
  have he : child O X ⊆ Xᶜ := compl_subset_compl.mpr subset_union_left
  have hv : Disjoint (D ∩ X) Xᶜ := disjoint_compl_right.mono_left inter_subset_right
  have hn : ((D ∩ P) ∪ child O P) \ child O X ⊆ D ∩ X := by
    intro x h
    obtain ⟨hl,hh⟩ := mem_sdiff.mp h
    obtain ⟨hd,hp⟩ := mem_inter.mp ((mem_union.mp hl).resolve_right (fun h => hh (hs h)))
    exact mem_inter.mpr ⟨hd,(mem_union.mp (notMem_compl.mp hh)).resolve_right
      (disjoint_left.mp ho hp)⟩
  have hf := ha.restrict (T := (D ∩ X) ∪ Xᶜ) (union_subset (inter_subset_left.trans hd) (compl_subset_compl.mpr hx))
  have hh := (Dominates.join hl he hv).gain hg hl hl rfl hn hs hv hf
  exact (ht.restrict inter_subset_right) hh

omit [Fintype α] in
theorem deletion_transfer
    (hl : F.Laws) (hp : M.permit = F.permit) (hz : M.price ∅ = 0)
    (h : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ P → (F.extraModel S).step X Y ≤ M.step X Y)
    (ht : F.Fixed (F.relative S q) S ((D ∩ P) ∪ S)) : M.Fixed (· < q) ∅ (D ∩ P) := by
  rintro ⟨Z,hz',⟨p,hp',hb⟩,hs⟩
  have hv : (F.extraModel S).Reaches (· < q) ∅ Z := by
    refine ⟨p,hp'.transfer (fun _ hm => by rw [hp] at hm; exact hm),?_⟩
    intro e he
    obtain ⟨_,ha,ht,_⟩ := hp'.mem he
    exact (h ha.1 (ht.trans (hz'.trans inter_subset_right))).trans_lt (hb e he)
  have hr := hv.liftExtras hl
  rw [empty_union] at hr
  rw [hz] at hs
  have hh := h (Subset.rfl (s := Z)) (hz'.trans inter_subset_right)
  exact ht ⟨_,union_subset_union_left hz',hr,sub_neg.mp (hh.trans_lt hs)⟩

end Planar.Sweep.Local
end

-- Planar.FilterBack
section
/-!
# The deletion cost at each marked or unmarked occurrence
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α ι : Type} [DecidableEq α] {M F H : Model α Refined}
    {L N P Q S T U W O X Y Z A B J D R G : Finset α} {q : Refined} {c : Colors α}
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {i : ι} {a : Atom α} {t : Bool}
open Held Full
variable {b : Boundary ι α} {E : Finset ι} {ρ : ι → Bool} {v : α}

lemma miss_union_clear (hd : Disjoint D L) (X : Finset α) :
    miss D (X ∪ L) = miss D X := by
  apply bit_eq.mpr
  apply not_congr
  exact ⟨fun h _ ha => (mem_union.mp (h ha)).resolve_right (disjoint_left.mp hd ha),
    fun h => h.trans subset_union_left⟩

lemma slots_away (D : Finset α) (h : Disjoint S X) (Y : Finset α) :
    0 ≤ (Atom.slots D S).charge X Y := by
  have he : miss S X = miss S ∅ := by
    simpa only [empty_union] using miss_union_clear h ∅
  rw [Atom.charge,he,add_sub_cancel_right]
  exact (bit_bounds _).1

lemma SlitRule.deletion [Fintype α] (h : SlitRule c D a) (hi : X ⊆ Y) (hp : Y ⊆ c.P) :
    fee D (X ∪ c.L) (Y ∪ c.L) ≤ a.charge X Y + fee D c.L c.L := by
  have hd := c.pl.mono_left (hi.trans hp)
  cases h with
  | plain =>
    have hh := fee_join D hi c.L
    rw [disjoint_iff_inter_eq_empty.mp hd,show fee D ∅ ∅ = 0 from fee_disjoint (by simp) (by simp),add_zero] at hh
    exact hh
  | skip he =>
    have ht := he.elim (fun h => h.2.1) (fun h => Colors.tri_meets h (Subset.rfl (s := c.L)))
    exact (fee_nonpos hi ht).trans (le_add_of_nonneg_left (slots_away ∅ (by simp) _))
  | forward he =>
    exact (fee_nonpos hi he.2.1).trans (le_add_of_nonneg_left
      (slots_away _ (hd.symm.mono_left inter_subset_right) _))
  | backward he =>
    have hm : Disjoint (D ∩ (c.P ∪ c.O)) c.L :=
      (disjoint_union_left.mpr ⟨c.pl,c.lo.symm⟩).mono_left inter_subset_right
    have hu := (bit_bounds (¬ Disjoint (D ∩ c.L) Y)).1
    have hv : miss (D ∩ (c.P ∪ c.O)) c.L = miss (D ∩ (c.P ∪ c.O)) ∅ := by
      simpa only [empty_union] using miss_union_clear hm ∅
    rw [fee_eq_miss (union_subset_union_left hi) (fun h => he.2.1 (h.mono_right subset_union_right)),
      fee_eq_miss Subset.rfl he.2.1,
      Colors.miss_old D (Subset.rfl (s := c.L)),Colors.miss_old D (c := c) subset_union_right,
      miss_union_clear hm,hv,Atom.charge]
    change 0 ≤ hit (D ∩ c.L) Y at hu
    omega

theorem slit_delete [Fintype α] [Fintype ι] (ex : Expansion ds es d w)
    (h : ∀ i ∈ E, c.omega (d i) ∨ c.tri (d i)) (hi : X ⊆ Y) (hp : Y ⊆ c.P) :
    ((refined ds es perm).extraModel c.L).step X Y ≤
      ((slit d (c.boundary d) E ρ v).model w perm).step X Y := by
  rw [extraModel,sub_le_iff_le_add,price,refined_eval,refined_eval,ex.eval,ex.eval,
    slit_step,← total_add]
  exact total_mono ex.nonneg (fun i => (slit_rule h i).deletion hi hp)

end Planar.Sweep.Local
end
