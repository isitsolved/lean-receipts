import CapGreedyIX101

/- Aggregate pair-overlap accounting in the rank argument.
The independent placement estimate is kept as an explicit hypothesis. -/
namespace CapWindowIX101
open Lean.Grind Classical CapAD101 CapVal101
noncomputable section
set_option maxHeartbeats 1800000
variable {F ω ι α : Type} [Field F] {v : ω → Place F} {d : Divisors v}
  {X Y : ι → F} {s : List F} {P : F → Prop}
  {A : α → ι → F} {V R : List α} {W D Z : List (ι → F)} {J p T : Nat} {e : Quad α} {E : List (Quad α)}


def corners (e : Quad α) : List α := [e.a,e.b,e.c,e.d]

theorem mem_corners {a : α} : a ∈ corners e ↔ attends e a := by simp [corners,attends]

theorem mass_cons101 {a : α} (l : List α) (f : α → Nat) :
    mass (a::l) f = f a + mass l f := by simp [mass]

def familyFill (d : Divisors v) (P : F → Prop) (A : α → ι → F)
    (R : List α) (W D : List (ι → F)) := ∀ a ∈ R, Fills d P (A a) W D

theorem cover_family (b : Basis d P s) (A : α → ι → F) (R : List α) (W : List (ι → F)) :
    ∃ D : List (ι → F), D.length=totalDefect b A R W ∧ familyFill d P A R W D := by
  induction R with
  | nil => exact ⟨[],by simp [totalDefect,mass],by simp [familyFill]⟩
  | cons a R ih =>
    obtain ⟨D,hd,hD⟩ := ih
    obtain ⟨Z,hz,hZ⟩ := defect_attained b (A a) W
    refine ⟨Z++D,?_,?_⟩
    · rw [List.length_append,hz,hd]
      exact (mass_cons101 (a:=a) R (fun i => defect b (A i) W)).symm
    intro i hi x hx
    rcases List.mem_cons.mp hi with rfl|hmem
    · apply (hZ x hx).mono
      intro y h; simp only [List.mem_append] at h ⊢; grind
    · apply (hD i hmem x hx).mono
      intro y h; simp only [List.mem_append] at h ⊢; grind

theorem cover_mark (b : Basis d P s) (h : Design d V E A P J T) (W : List (ι → F))
    (he : e ∈ E) {i : α} (hi : attends e i) :
    ∃ D : List (ι → F), D.length+defect b (A i) W ≤ totalDefect b A (corners e) W + 2*T ∧
      familyFill d P A (corners e) W D := by
  let R := (corners e).erase i
  have hi' := mem_corners.mpr hi
  have sum : totalDefect b A (corners e) W = defect b (A i) W + totalDefect b A R W := by
    unfold totalDefect
    rw [mass_perm (List.perm_cons_erase hi'),mass_cons101]
  obtain ⟨D,hd,hD⟩ := cover_family b A R W
  obtain ⟨a,ha,hia,_⟩ := pick_third (h.properE e he) i i
  obtain ⟨c,hc,hac,hic⟩ := pick_third (h.properE e he) a i
  obtain ⟨r,t,_,_,rel,m,hm,_,u,hu,_,cut⟩ :=
    h.rows e he a i c (inner_of_attends ha hc hac) (inner_of_attends hi hc hic) hia.symm
  let Z := u.map (fun x => times x (A i))
  refine ⟨Z++D,?_,?_⟩
  · unfold Z
    rw [List.length_append,List.length_map,hd,sum]
    omega
  have old : ∀ j, attends e j → j ≠ i → Fills d P (A j) W (Z ++ D) := by
    intro j hj hji x hx
    have mem : j ∈ R := (List.mem_erase_of_ne hji).mpr (mem_corners.mpr hj)
    apply (hD j mem x hx).mono
    intro y h'; simp only [List.mem_append] at h' ⊢; grind
  intro j hj
  by_cases hji : j=i
  · subst j
    intro x hx
    obtain ⟨y,⟨_,hyr,hyt⟩,rem⟩ := cut x hx
    have ha' := old a ha hia.symm _ hyr
    have hc' := old c hc hic.symm _ hyt
    have rem' : VSpan d (Z++D++W) (times (x-y) (A i)) := by
      apply (rem.map_times _).mono
      exact fun _ h' => List.mem_append_left W (List.mem_append_left D h')
    have hl := VSpan.linear d (Z++D++W)
    have hsum := hl.add rem' (hl.add ha' hc')
    rwa [show (fun k => times (x-y) (A i) k + (times (y*r) (A a) k + times (y*t) (A c) k))=
        times x (A i) by funext k; unfold times; rw [rel]; grind] at hsum
  exact old j (mem_corners.mp hj) hji


def orderedPairs (V : List α) := V.flatMap (fun a => V.map (fun b => (a,b)))

theorem pair_count (V : List α) : (orderedPairs V).length=V.length*V.length := by
  have h := mass_flatMap V (fun a => V.map (fun b => (a,b))) (fun _ => 1)
  simp only [mass_const,List.length_map,Nat.mul_one] at h
  exact h

theorem pair_charge (h : Design d V E A P J T) (g : α × α → Nat) :
    mass E (fun e => mass (edges e) g) ≤ mass (orderedPairs V) g := by
  rw [←mass_flatMap]
  apply mass_subset (linear_shadow h.ne h.properE h.pairs)
  intro x hx
  obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp hx
  obtain ⟨ha,hb⟩ := all_endpoints (h.vertices e he) x hp
  exact List.mem_flatMap.mpr ⟨x.1,ha,List.mem_map.mpr ⟨x.2,hb,rfl⟩⟩

theorem mark_count (h : Design d V E A P J T) :
    E.length ≤ V.length*V.length := by
  have h' := pair_charge h (fun _ => 1)
  have six : ∀ e : Quad α, (edges e).length=6 := fun _ => rfl
  simp only [mass_const,six,pair_count,Nat.mul_one] at h'
  omega

/-- The remaining placement input. On each ordered pair one may use
the rounded-up trace of the product of two orthogonal projections.
The statement is independent of the incidence family and of T.
The additive cost p n² is exactly the rounding allowance. -/
def Price (b : Basis d P s) (A : α → ι → F) (V : List α) (W : List (ι → F))
    (p : Nat) (g : α × α → Nat) :=
  p*mass (orderedPairs V) g ≤
    2*V.length*totalDefect b A V W + p*(V.length*V.length) ∧
  ∀ e : Quad α, proper e → (∀ i ∈ corners e, i ∈ V) →
    ∀ D : List (ι → F), familyFill d P A (corners e) W D →
      totalDefect b A (corners e) W ≤ D.length+2*mass (edges e) g

def Placement (d : Divisors v) (α : Type) :=
  ∀ (ι : Type) (P : F → Prop) (s : List F) (b : Basis d P s) (A : α → ι → F)
    (V : List α) (W : List (ι → F)) (p : Nat), Linear d P → V.Nodup →
    0 < p → Saturated b A V W p → ∃ g : α × α → Nat, Price b A V W p g

theorem slot_bound (b : Basis d P s) (h : Design d V E A P J T)
    {g : α × α → Nat} (price : Price b A V W p g) (he : e ∈ E) {i : α}
    (hi : attends e i) : defect b (A i) W ≤ 2*T+2*mass (edges e) g := by
  obtain ⟨D,len,hfill⟩ := cover_mark b h W he hi
  have mem : ∀ j ∈ corners e, j ∈ V := by
    intro j hj
    have := h.vertices _ he
    simp [corners] at hj
    grind
  have := price.2 e (h.properE _ he) mem D hfill
  omega


theorem incidence_sum (b : Basis d P s) (h : Design d V E A P J T)
    {g : α × α → Nat} (price : Price b A V W p g) :
    V.length*totalDefect b A V W ≤
      8*J*(T*(V.length*V.length)+mass (orderedPairs V) g) := by
  let f := fun i e => tick (attends e i) * defect b (A i) W
  have low : V.length*totalDefect b A V W ≤ J*mass V (fun i => mass E (f i)) := by
    unfold totalDefect
    rw [←mass_mul,←mass_mul]
    apply mass_mono
    intro i hi
    unfold f
    rw [mass_mulR,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (h.degree i hi)
  have high : ∀ e ∈ E, mass V (fun i => f i e) ≤ 8*(T+mass (edges e) g) := by
    intro e he
    let u := 2*T+2*mass (edges e) g
    have one : mass V (fun i => f i e) ≤ mass V (fun i => tick (attends e i)*u) := by
      apply mass_mono
      intro i _
      unfold f tick
      split
      · rename_i hi
        exact Nat.mul_le_mul_left _ (slot_bound b h price he hi)
      · simp
    rw [mass_mulR] at one
    have two := Nat.le_trans one (Nat.mul_le_mul_right u (incident_four h.nv e))
    unfold u at two
    omega
  rw [mass_comm V E f] at low
  have hh := mass_mono high
  rw [mass_mul,mass_add,mass_const] at hh
  have bound := Nat.le_trans low (Nat.mul_le_mul_left J hh)
  rw [show J*(8*(E.length*T + mass E (fun e => mass (edges e) g))) =
          8*J*(T*E.length + mass E (fun e => mass (edges e) g)) by grind] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_left T (mark_count h)) (pair_charge h g)))

def chargeRate (J : Nat) := 32*(J+1)
def windowRate (J : Nat) := 128*(J+1)^2

theorem arithmetic_bound {n q t m B : Nat} (hn : 0<n)
    (low : n*q ≤ 8*J*(t*(n*n)+m))
    (high : chargeRate J*m ≤ 2*n*q+chargeRate J*(n*n))
    (size : windowRate J*(1+t) ≤ B) :
    8*J*q ≤ n*B := by
  let r := chargeRate J
  have hpos : 0<r := by unfold r chargeRate; omega
  have gain : (r*n*q) ≤ 8*J*r*(1+t)*(n*n)+16*J*n*q := by
    calc
      r*n*q = r*(n*q) := Nat.mul_assoc _ _ _
      _ ≤ r*(8*J*(t*(n*n)+m)) := Nat.mul_le_mul_left r low
      _ = 8*J*(r*t*(n*n)+r*m) := by grind
      _ ≤ 8*J*(r*t*(n*n)+(2*n*q+r*(n*n))) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left high _)
      _ = 8*J*r*(1+t)*(n*n)+16*J*n*q := by grind
  have half : r*n*q ≤ 16*J*r*(1+t)*(n*n) := by
    have balance : 2*(16*J*n*q) ≤ r*n*q := by
      rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc]
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      unfold r chargeRate
      omega
    rw [show 16*J*r*(1+t)*(n*n)=2*(8*J*r*(1+t)*(n*n)) by grind]
    omega
  have cut : q ≤ 16*J*(1+t)*n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hpos hn)
    rwa [show r*n*(16*J*(1+t)*n)=16*J*r*(1+t)*(n*n) by grind]
  have a : 128*J^2 ≤ windowRate J :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ J) 2)
  have size' := Nat.le_trans (Nat.mul_le_mul_right (1+t) a) size
  have result := Nat.mul_le_mul_left (8*J) cut
  rw [show 8*J*(16*J*(1+t)*n)=n*(128*J^2*(1+t)) by grind] at result
  exact Nat.le_trans result (Nat.mul_le_mul_left n size')


theorem placement_rank (place : Placement d α) (J : Nat) :
    SubspaceRank d α J (2*chargeRate J) (windowRate J) := by
  intro ι V E A P T hp finite large h
  obtain ⟨s,b⟩ := make_basis d finite
  obtain ⟨u,hu,hmem,hi⟩ := large
  have size := Nat.le_trans hu (hi.le (fun x hx => b.span _ (hmem x hx)))
  have len : 0<s.length := by
    have pos : 0<windowRate J :=
      Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos J))
    exact Nat.lt_of_lt_of_le (Nat.mul_pos pos (by omega)) size
  have hp' : 0<chargeRate J := by unfold chargeRate; omega
  obtain ⟨W,hw,hs⟩ := saturation b A V (chargeRate J)
  apply recover b hp len hw
  by_cases hn : 0<V.length
  · obtain ⟨g,price⟩ := place ι P s b A V W _ hp h.nv hp' hs
    exact arithmetic_bound hn (incidence_sum b h price) price.1 size
  · have empty : V=[] := List.length_eq_zero_iff.mp (by omega)
    simp [empty,totalDefect,mass]

theorem placement_basis {z : F} (res : ConstantResidue d) (hz : 0<sizeH d z)
    (place : Placement d α) (J : Nat) :
    BasisIX d α J (2*chargeRate J) (anchorCost (2*chargeRate J) (2*windowRate J*sizeH d z)) :=
  rank_basis res hz (placement_rank place J)

end
end CapWindowIX101
#print axioms CapWindowIX101.cover_mark
#print axioms CapWindowIX101.incidence_sum
#print axioms CapWindowIX101.placement_rank
#print axioms CapWindowIX101.placement_basis
