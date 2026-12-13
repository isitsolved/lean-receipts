import CapRectOrder101

/- Concentration on one slope forces one common affine line carrying
almost every member of each of the four role pools. -/
namespace CapPacking101
open Lean.Grind Classical CapRank101 CapCart101 CapLedger101
open CapWide101 (cnt cnt_zero cnt_succ cnt_mul cnt_add cnt_mono cnt_pos
  uniform_exists mass_const)
open Lean.Grind.OrderedRing (mul_nonneg mul_pos mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right mul_lt_mul_of_pos_left mul_lt_mul_of_pos_right)
noncomputable section
set_option maxHeartbeats 1300000
variable {F V H I R : Type} [Field F] [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {L : List H} {A B C D : Slice H V} {w u : H → R} {t p κ : R}
  {a b : List V} {f g : V → R}

open CapBinary101 (choose mem_choose sub_choose mass_choose mass_partition)
open CapSector101 (Plane sector)
variable {G : H → Prop} {P : V → Prop} {z : H}


omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem select_mass (L : List H) (G : H → Prop) (w : H → R) :
    mass (choose L G) w=mass L (fun z => w z*ind R (G z)) := by
  rw [mass_choose]
  apply mass_congr
  intro z _
  unfold mask ind
  split <;> grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem select_vol (R : Type) [Field R] (a : List V) (P : V → Prop) :
    wt R a (choose a P)=avg a (vote R P) := by
  have h := select_mass a P (fun _ => (1:R))
  rw [mass_one] at h
  simp only [Semiring.one_mul] at h
  unfold wt avg vote
  rw [h]

theorem select_total (ha : 0<a.length) (P : V → Prop) :
    avg a (vote R P)+avg a (vote R (fun x => ¬P x))=1 := by
  rw [avg,avg,←Semiring.right_distrib,←mass_add]
  have hm (x : V) (_ : x∈a) : vote R P x+vote R (fun x => ¬P x) x=1 := by
    by_cases h : P x
    · simp [vote,ind,h];grind
    simp [vote,ind,h];grind
  rw [mass_congr a hm,mass_one]
  exact Field.mul_inv_cancel (by have := vol_pos (R:=R) ha; grind)

/-- Distinct parallel lines have disjoint footprints in a finite role. -/
def Separate (L : List H) (A : Slice H V) :=
  ∀ z∈L, ∀ y∈L, ∀ a∈A.cell z, a∈A.cell y → z=y

theorem separate_sum {J : List H} (nd : J.Nodup) (ha : Sound L A) (sub : J⊆L)
    (sep : Separate J A) : mass J (A.frac R)≤1 := by
  have nc := unroll_nd (F:=A.cell) nd (fun z hz => ha.nd.sublist (ha.sub z (sub hz))) sep
  have mem : ∀ a∈J.flatMap A.cell, a∈A.pool := by
    intro a hh
    obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hh
    exact (ha.sub _ (sub hz)).subset hm
  have h := mass_inj _ _ (fun x => x) (fun _ => (1:R)) (fun _ => by grind)
    nc mem (fun _ _ _ _ he => he)
  rw [unroll,mass_one] at h
  simp only [mass_one] at h
  have pos := vol_pos (R:=R) ha.positive
  have p := inv_pos pos
  have h' := mul_le_mul_of_nonneg_right h (show 0≤(vol R A.pool)⁻¹ by grind)
  rw [Field.mul_inv_cancel (show vol R A.pool≠0 by grind)] at h'
  unfold Slice.frac wt
  rwa [mass_mul_right]

theorem elem_bound (hz : z∈L) (nn : ∀ x∈L, 0≤w x) : w z≤mass L w := by
  induction L with
  | nil => simp at hz
  | cons y L ih =>
    have h₀ := nn y List.mem_cons_self
    have tail : ∀ x∈L, 0≤w x := fun x hx => nn x (List.mem_cons_of_mem y hx)
    rw [mass_cons]
    rcases List.mem_cons.mp hz with rfl|hm
    · have := mass_nonneg _ tail; grind
    have := ih hm tail
    grind

theorem common_large (ad : Regular L w t A D) (ab : Regular L w t A B)
    (hp : 0<p) (sm : p≤1) (ht : 128*t=p*p)
    (hP : Tags L D P G) (big : 1-4*p<avg D.pool (vote R P)) :
    1-5*p<mass (choose L G) (fracPair R A B) := by
  have read := (ad.read (g:=vote R P) (fun _ => ind_unit _) hP.matching).2
  have wei := (ab.weights (χ:=fun z => ind R (G z)) (fun _ _ => ind_unit _)).1
  have := mul_le_mul_of_nonneg_left sm (show 0≤p by grind)
  rw [select_mass]
  grind

theorem dominant_one {J : List H} (ha : Sound L A) (hb : Sound L B)
    (sub : J⊆L) (hsize : 5*p≤1) (hB : mass J (B.frac R)≤1)
    (hAB : 1-5*p<mass J (fracPair R A B)) :
    ∃ z∈J, 1-5*p<A.frac R z := by
  have pos : 0<J.length := by
    apply Nat.pos_of_ne_zero; intro h
    have hz := List.eq_nil_of_length_eq_zero h
    rw [hz,mass_nil] at hAB
    grind
  obtain ⟨z,hz,top⟩ := CapSlopeOrder101.max_at J pos (A.frac R)
  refine ⟨z,hz,?_⟩
  have bound := mass_le J (f:=fracPair R A B) (g:=fun a => A.frac R z*B.frac R a)
    (fun a hm => mul_le_mul_of_nonneg_right (top a hm)
      (show 0≤B.frac R a by have hh := (hb.frac (R:=R) (sub hm)).1; grind))
  rw [mass_mul] at bound
  have := mul_le_mul_of_nonneg_left hB
    (show 0≤A.frac R z by have hh := (ha.frac (R:=R) (sub hz)).1; grind)
  grind

theorem dominant_two {J : List H} (ha : Sound L A) (hb : Sound L B)
    (sub : J⊆L) (hA : mass J (A.frac R)≤1) (hAB : 1-5*p<mass J (fracPair R A B))
    (hz : z∈J) (big : 1-5*p<A.frac R z) : 1-10*p<B.frac R z := by
  have h := elem_bound hz (w:=fun a => A.frac R a-fracPair R A B a) (by
    intro a hm
    have h₀ := ha.frac (R:=R) (sub hm)
    have h₁ := hb.frac (R:=R) (sub hm)
    have := mul_le_mul_of_nonneg_left h₁.2 (show 0≤A.frac R a by grind)
    unfold fracPair; grind)
  rw [mass_sub] at h
  have h₀ := ha.frac (R:=R) (sub hz)
  have h₁ := hb.frac (R:=R) (sub hz)
  have := mul_le_mul_of_nonneg_right h₀.2 (show 0≤B.frac R z by grind)
  unfold fracPair at *
  grind


omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem parallel (h : Regular L w t A D) (spread : ∀ z∈L, G z → D.cell z=choose D.pool P) :
    Separate (choose L G) A := by
  intro z hz y hy a ha ha'
  obtain ⟨hz,hz'⟩ := (mem_choose _ _).mp hz
  obtain ⟨hy,hy'⟩ := (mem_choose _ _).mp hy
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (h.right.live z hz))
  exact h.packs _ hz _ hy _ ha ha' v hv (by rw [spread _ hy hy',←spread _ hz hz'];exact hv)

theorem dominant (root : PositiveRoots R)
    (ab : Regular L w t A B) (ac : Regular L w t A C)
    (ad : Regular L w t A D) (bd : Regular L w t B D)
    (hp : 0<p) (sm : 5*p≤1) (ht : 128*t=p*p)
    (e : Plane F R) (d : R × R) (x y : V → F) (m : H → F)
    (narrow : ∀ z∈L, ∀ a∈A.cell z, ∀ b∈B.cell z, sector e d (x a) (x b))
    (mark : ∀ z∈L, ∀ a∈A.cell z, ∀ b∈B.cell z, y b-y a=m z*(x b-x a))
    (whole : ∀ z∈L, D.cell z=choose D.pool (fun a => y a=m z)) :
    ∃ z∈L, 1-10*p<A.frac R z ∧ 1-10*p<B.frac R z ∧
      1-10*p<C.frac R z ∧ 1-10*p<D.frac R z := by
  have small : p≤1 := by grind
  have slope (z) (hz : z∈L) (a) (ha : a∈D.cell z) : y a=m z := by
    rw [whole _ hz] at ha
    exact ((mem_choose _ _).mp ha).2
  obtain ⟨o,h₀⟩ := slope_concentrate root ab ad bd hp small ht e d x y m narrow mark slope
  let P := fun a => (e.re (y a),e.im (y a))=o
  let G := fun z => (e.re (m z),e.im (m z))=o
  have tags : Tags L D P G := by
    intro z hz a ha
    unfold P G
    rw [slope _ hz _ ha]
  have big : 1-4*p<avg D.pool (vote R P) := by
    have ht := select_total (R:=R) ad.right.positive P
    change avg D.pool (vote R (fun x => ¬ P x)) < 4*p at h₀
    grind
  have spread (z) (hz : z∈L) (hg : G z) : D.cell z=choose D.pool P := by
    rw [whole _ hz]
    have he : (fun a => y a=m z)=P := by
      funext a
      apply propext
      unfold P
      unfold G at hg
      rw [←hg]
      exact ⟨fun hh => by rw [hh],fun hh => e.inj (congrArg Prod.fst hh) (congrArg Prod.snd hh)⟩
    rw [he]
  have nd := ad.nd.sublist (sub_choose L G)
  have sub := (sub_choose L G).subset
  have sA := separate_sum (R:=R) nd ad.left sub (parallel ad spread)
  have sB := separate_sum (R:=R) nd bd.left sub (parallel bd spread)
  have hAB := common_large ad ab hp small ht tags big
  have hAC := common_large ad ac hp small ht tags big
  obtain ⟨z,hz,ha⟩ := dominant_one ad.left bd.left sub sm sB hAB
  have hb := dominant_two ad.left bd.left sub sA hAB hz ha
  have hc := dominant_two ad.left ac.right sub sA hAC hz ha
  obtain ⟨hz,hg⟩ := (mem_choose _ _).mp hz
  refine ⟨z,hz,by grind,hb,hc,?_⟩
  rw [Slice.frac,spread z hz hg,select_vol]
  grind

end
end CapPacking101
#print axioms CapPacking101.separate_sum
#print axioms CapPacking101.common_large
#print axioms CapPacking101.dominant
