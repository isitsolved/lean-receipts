import B26.Maximum

/-! A witness in the unrestricted coordinates. Add disjoint pairs one
at a time. The final two orbitals always occur together in the product
and on opposite sides of the three-particle cut. -/
namespace B26.Fock
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def vacuum : State ι := fun s => if s = ∅ then 1 else 0

omit [Fintype ι] in
lemma vac_deg : Degree 0 (vacuum : State ι) := by
  intro s hs; simp [vacuum,show s ≠ ∅ by intro h; simp [h] at hs]

lemma vac_sq : sq (vacuum : State ι) = 1 := by
  rw [sq_eq,sum_eq_single_of_mem ∅ (mem_univ _)]
  · simp [vacuum]
  · intro t _ ht; simp [vacuum,ht]

omit [Fintype ι] in
lemma vac_ann (i : ι) : ann i vacuum = 0 := by
  funext s; simp [vacuum,ann]

omit [Fintype ι] in
lemma vac_right (x : State ι) : wedge x vacuum = x := by
  funext s
  rw [wedge,sum_eq_single_of_mem s (mem_powerset.mpr Subset.rfl)]
  · simp [vacuum,sign,phase]
  intro t ht hn
  have h : s \ t ≠ ∅ := fun e => hn (Subset.antisymm (mem_powerset.mp ht)
    (sdiff_eq_empty_iff_subset.mp e))
  simp [vacuum,h]

omit [Fintype ι] in
lemma still_empty {i j : ι} {x : State ι} (h : i ≠ j) (hx : ann i x = 0) :
    ann i (cre j x) = 0 := by
  have e := car_index i j x
  simp [h,hx,show cre j (0:State ι) = 0 by funext s; simp [cre]] at e
  exact e

lemma full_sq {i : ι} {x : State ι} (h : ann i x = 0) : sq (cre i x) = sq x := by
  have e := car_index i i x
  rw [if_pos rfl,h,show cre i (0:State ι) = 0 by funext s; simp [cre],add_zero] at e
  rw [sq,adjoint,e]; rfl

lemma orth_sq {i : ι} {y : State ι} (hy : ann i y = 0) (x : State ι) (t : ℝ) :
    sq (t • cre i x + y) = sq (cre i x)*t^2 + sq y := by
  rw [sq_expand,adjoint,hy,show ip x (0:State ι) = 0 by simp [ip]]
  ring

omit [Fintype ι] in
lemma separate {s : Finset ι} {n : ℕ} (hs : s.card = 2*n+2) :
    ∃ i j : ι, ∃ t : Finset ι, i ≠ j ∧ i ∉ t ∧ j ∉ t ∧
      t.card = 2*n ∧ s = insert i (insert j t) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  have a := card_erase_of_mem hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (s.erase i).card by omega)
  have b := card_erase_of_mem hj
  exact ⟨i,j,(s.erase i).erase j,Ne.symm (mem_erase.mp hj).1,by simp,by simp,by omega,
    by rw [insert_erase hj,insert_erase hi]⟩

omit [Fintype ι] in
lemma pair_square {g : State ι} (hg : Degree 2 g) (i j : ι) :
    let a := cre i (cre j vacuum)
    wedge (a+g) (a+g) = (2:ℝ) • cre i (cre j g) + wedge g g := by
  let a := cre i (cre j vacuum)
  have ha (z : State ι) : wedge a z = cre i (cre j z) := by
    unfold a
    rw [cre_wedge_l,cre_wedge_l,wedge_empty vac_deg]
    simp [vacuum]
  have e : wedge a a = 0 := by
    rw [ha]
    funext s
    by_cases h : i ∈ s
    · simp [cre,h,a]
    · simp [cre,h]
  have e' : wedge g a = cre i (cre j g) := by
    unfold a
    rw [cre_wedge_r hg,cre_wedge_r hg,vac_right]
    norm_num
  change wedge (a+g) (a+g) = _
  rw [wedge_al,wedge_ar,wedge_ar,e,zero_add,ha,e',← add_assoc,two_smul]

theorem uniform_pairs (s : Finset ι) {n : ℕ} (hs : s.card = 2*n) :
    ∃ g : State ι, Degree 2 g ∧ (∀ i ∉ s, ann i g = 0) ∧ sq g = (n:ℝ) ∧
      sq (wedge g g) = 2*(n:ℝ)*(n-1) := by
  induction n generalizing s with
  | zero =>
    refine ⟨0,fun _ _ => rfl,fun i _ => ?_,?_,?_⟩
    · funext t; simp [ann]
    · simp [sq_eq]
    · simp [wedge,sq_eq]
  | succ n ih =>
    obtain ⟨i,j,t,hij,hi,hj,ht,rfl⟩ := separate (n := n) (s := s) (by omega)
    obtain ⟨g,hg,he,hn,hw⟩ := ih t ht
    have hy : ann i (wedge g g) = 0 := by
      rw [ann_wedge hg,he i hi]
      funext s; simp [wedge]
    refine ⟨cre i (cre j vacuum) + g,?_,?_,?_,?_⟩
    · intro r hr
      rw [Pi.add_apply,cre_deg (cre_deg vac_deg j) i r hr,hg r hr,zero_add]
    · intro k hk
      simp only [mem_insert,not_or] at hk
      rw [ann_add,still_empty hk.1 (still_empty hk.2.1 (vac_ann k)),he k hk.2.2,zero_add]
    · have e := orth_sq (he i hi) (cre j vacuum) 1
      rw [one_smul,full_sq (still_empty hij (vac_ann i)),full_sq (vac_ann j),vac_sq,hn] at e
      rw [e]; push_cast; ring
    · rw [pair_square hg,orth_sq hy,full_sq (still_empty hij (he i hi)),full_sq (he j hj),hn,hw]
      push_cast; ring

theorem locked_witness {m : ℕ} (hm : Fintype.card ι = 2*m) (hn : 3 ≤ m) :
    ∃ x y : State ι, Degree 3 x ∧ Degree 3 y ∧
      0 < sq x ∧ 0 < sq y ∧
      sq (wedge x y) = (2-4/((Fintype.card ι : ℝ)-2)) * sq x * sq y := by
  obtain ⟨i,j,t,hij,hi,hj,ht,_⟩ :=
    separate (s := (univ : Finset ι)) (n := m-1) (by rw [card_univ]; omega)
  obtain ⟨g,hg,he,hs,hw⟩ := uniform_pairs t ht
  have hz (k : ι) (hk : k ∉ t) : ann k (wedge g g) = 0 := by
    rw [ann_wedge hg,he k hk]
    funext s; simp [wedge]
  have hp : 0 < sq g := by rw [hs]; exact_mod_cast (show 0 < m-1 by omega)
  refine ⟨cre i g,cre j g,cre_deg hg i,cre_deg hg j,
    by rwa [full_sq (he i hi)],by rwa [full_sq (he j hj)],?_⟩
  rw [cre_wedge_l,cre_wedge_r hg,show (-1:ℝ)^2 = 1 by norm_num,one_smul,
    full_sq (still_empty hij (hz i hi)),full_sq (hz j hj),hw,full_sq (he i hi),
    full_sq (he j hj),hs,hm]
  have h : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have h2 : (2:ℝ)*m-2 ≠ 0 := by linarith
  have h3 : (m:ℝ)-1 ≠ 0 := by linarith
  rw [Nat.cast_sub (show 1 ≤ m by omega)]
  push_cast
  field_simp
  ring

end
end B26.Fock

/-! The other cut sizes follow from the middle cut by the parity
reduction and the single-orbital bound on either side. -/
namespace B26.Fock
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem right_one (p : ℕ) : Bound ι p 1 1 := by
  intro x y hx hy
  have e : wedge x y = ((-1:ℝ)^p) • wedge y x := by
    conv_lhs => rhs; rw [← vac_right y,wedge_one hy]
    rw [wedge_one hy,create,create,wedge_rsum,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [wedge_cr,cre_wedge_r hx,vac_right,smul_comm]
  rw [e]
  have s : ∀ z : State ι, sq (((-1:ℝ)^p) • z) = sq z := by
    intro z
    unfold sq
    rw [ip_smul,ip_comm z,ip_smul,← mul_assoc, ← mul_pow]
    simp
  rw [s,one_mul,mul_comm (sq x)]
  simpa only [one_mul] using pauli p y x hy hx

theorem empty_bound (p : ℕ) : Bound ι 0 p 1 := by
  intro x y hx _
  have h : sq x = ‖x ∅‖^2 := by
    rw [sq_eq,sum_eq_single_of_mem ∅ (mem_univ _)]
    intro t _ ht; simp [hx t (mt card_eq_zero.mp ht)]
  rw [wedge_empty hx,h,one_mul,sq_eq,sq_eq,mul_sum]
  apply le_of_eq
  exact sum_congr rfl fun s _ => by simp [mul_pow]

theorem all_six_core {m : ℕ} (hm : Fintype.card ι = 2*m) (hn : 3 ≤ m)
    (mid : DensityBound ι 6 3 (catalogue m 3 3)) (K : ℕ) (hk : K ≤ 6) :
    DensityBound ι 6 K (catalogue m 3 K) := by
  have h5 : DensityBound ι 6 5 (catalogue m 3 5) := by
    have he : catalogue m 3 5 = 1 := by
      rw [← yang_catalogue hn (by decide),yang_swap,yang_choose]
      norm_num
    rw [he]
    exact (density_iff (p := 5) (q := 1) zero_le_one).mpr (right_one 5)
  have cases : K = 0 ∨ K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 ∨ K = 5 ∨ K = 6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have he : catalogue m 3 0 = 1 := by simp [catalogue]
    rw [he]
    exact (density_iff (p := 0) (q := 6) zero_le_one).mpr (empty_bound 6)
  · have he : catalogue m 3 1 = 1 := by simp [catalogue]
    rw [he]
    exact (density_iff (p := 1) (q := 5) zero_le_one).mpr (pauli 5)
  · exact yang_two hm hn (by decide)
  · exact mid
  · exact density_step (k := 2) hm hn (by decide) (by decide) mid
  · exact h5
  · exact density_step (k := 3) hm hn (by decide) (by decide) h5

end
end B26.Fock
