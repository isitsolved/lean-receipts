import CapWeave101
import CapUnique101

noncomputable section
namespace CapCub101
open Classical Module
set_option maxHeartbeats 900000

variable {W Z : Space} {s t : Finset Pt} {p q l : Form} {x y : Pt}


variable {X Y T : ℕ → Pt}

theorem omitFew (few : Few L s 4) (hl : l ∈ L) (nl : l ≠ 0)
    {U : ℕ → Pt} {b : Finset ℕ} (hin : ∀ i ∈ b, U i ∈ s)
    (inj : Set.InjOn U ↑b) : b.card ≤ 4 + (b.filter fun i => l (U i) ≠ 0).card := by
  let F := b.filter fun i => l (U i) = 0
  have hF := Finset.filter_subset (fun i => l (U i) = 0) b
  have hsub : F.image U ⊆ s := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hin _ (hF hi)
  have he : l ∈ van L (F.image U) := by
    refine ⟨hl,fun x hx => ?_⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hi).2
  have hf := few _ hsub l he nl
  rw [Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.mpr hF))] at hf
  exact (Finset.card_filter_add_card_filter_not (s:=b) (fun i => l (U i) = 0)).symm.le.trans
    (Nat.add_le_add_right hf _)

theorem Patch.xin (h : Patch s X Y T) (i : ℕ) (hi : i < 40) : X i ∈ s := by
  obtain ⟨r⟩ := h.cell i 1 (i+1) hi (by decide) (by omega) (by omega) rfl
  exact r.h₁

theorem Patch.yin (h : Patch s X Y T) (j : ℕ) (hj : j < 40) : Y j ∈ s := by
  obtain ⟨r⟩ := h.cell 1 j (j+1) (by decide) hj (by omega) (by omega) (by omega)
  exact r.h₂

theorem Patch.tin (h : Patch s X Y T) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 40) : T j ∈ s := by
  obtain ⟨r⟩ := h.cell 1 (j-1) j (by decide) (by omega) hj hj' (by omega)
  exact r.h₃

theorem Patch.pick (h : Patch s X Y T) (hl : l ∈ L) (nl : l ≠ 0) :
    ∃ i < 5, l (X i) ≠ 0 ∧ ∃ b : Finset ℕ, b.card = 3 ∧
      ∀ j ∈ b, 1 ≤ j ∧ j ≤ 12 ∧ l (Y j) ≠ 0 ∧ l (T (i+j)) ≠ 0 := by
  have h5 (i) (hi : i ∈ Finset.range 5) : i < 40 := (Finset.mem_range.mp hi).trans (by decide)
  have hx := omitFew h.few hl nl (fun _ hi => h.xin _ (h5 _ hi)) (h.ix.mono (fun _ => h5 _))
  rw [Finset.card_range] at hx
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero
    (show ((Finset.range 5).filter fun i => l (X i) ≠ 0).card ≠ 0 by omega))
  obtain ⟨hi',hi''⟩ := Finset.mem_filter.mp hi
  have lt := Finset.mem_range.mp hi'
  let b := (Finset.range 13).erase 0
  have bsize : b.card = 12 := by
    unfold b
    rw [Finset.card_erase_of_mem (by simp),Finset.card_range]
  have hb (j) (hj : j ∈ b) : 1 ≤ j ∧ j ≤ 12 := by
    obtain ⟨h0,h1⟩ := Finset.mem_erase.mp hj
    have := Finset.mem_range.mp h1
    omega
  have hy := omitFew h.few hl nl (b:=b) (U:=Y) (fun j hj => h.yin j (by have := hb j hj; omega))
    (h.iy.mono (fun j hj => show j < 40 by have := hb j hj; omega))
  let c := b.filter fun j => l (Y j) ≠ 0
  have hc (j) (hj : j ∈ c) : 1 ≤ i+j ∧ i+j ≤ 40 := by
    have := hb _ (Finset.mem_filter.mp hj).1
    omega
  have ht := omitFew h.few hl nl (b:=c) (U:=fun j => T (i+j))
    (fun j hj => h.tin _ (hc j hj).1 (hc j hj).2)
    (fun _ hu _ hv e => Nat.add_left_cancel (h.it (hc _ hu) (hc _ hv) e))
  change b.card ≤ 4 + c.card at hy
  obtain ⟨u,hu,nu⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (c.filter fun j => l (T (i+j)) ≠ 0).card by omega)
  refine ⟨i,lt,hi'',u,nu,fun j hj => ?_⟩
  obtain ⟨hj',hj''⟩ := Finset.mem_filter.mp (hu hj)
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_filter.mp hj'
  exact ⟨(hb j hj₁).1,(hb j hj₁).2,hj₂,hj''⟩

theorem Row.contains {a b c z : Pt} (r : Row s a b c) (h : Geo s)
    (hl : l ∈ L) (nl : l ≠ 0) (hr : full l a b c) (hz : l z = 0) : r.l z = 0 := by
  exact linethird (h.sub (Finset.insert_subset r.h₁ (Finset.singleton_subset_iff.mpr r.h₂)))
    (Finset.card_eq_two.mpr ⟨a,b,r.xy,rfl⟩)
    ⟨hl,by simp [hr.1,hr.2.1]⟩ nl hz ⟨r.hl,by simp [r.hₐ,r.hᵦ]⟩

theorem Patch.clean (h : Patch s X Y T) (hp : Grown p X Y T 40) (np : p ≠ 0) :
    ¬∃ q ∈ Q, ∃ l ∈ L, q * l = p := by
  rintro ⟨q,hq,l,hl,rfl⟩
  have nl : l ≠ 0 := fun e => np (by rw [e,mul_zero])
  have nq : q ≠ 0 := fun e => np (by rw [e,zero_mul])
  obtain ⟨i,hi,nx,b,nb,hb⟩ := h.pick hl nl
  have get (j) (hj : j ∈ b) : Nonempty (Tile s X Y T i j (i+j)) ∧
      full q (X i) (Y j) (T (i+j)) := by
    obtain ⟨hj1,hj2,ny,nt⟩ := hb j hj
    refine ⟨h.cell i j _ (by omega) (by omega) (by omega) (by omega) rfl,
      (mul_eq_zero.mp (hp.1 i (by omega))).resolve_right nx,
      (mul_eq_zero.mp (hp.2.1 j (by omega))).resolve_right ny,
      (mul_eq_zero.mp (hp.2.2 _ (by omega) (by omega))).resolve_right nt⟩
  obtain ⟨a,c,d,hac,had,hcd,eq⟩ := Finset.card_eq_three.mp nb
  have ha : a ∈ b := by simp [eq]
  have hc : c ∈ b := by simp [eq]
  have hd : d ∈ b := by simp [eq]
  obtain ⟨⟨r⟩,hr⟩ := get a ha
  obtain ⟨g,hg,he⟩ := r.toRow.factorQ h.geo hq hr
  have ng : g ≠ 0 := fun e => nq (by rw [←he,e,mul_zero])
  have second (j) (hj : j ∈ b) (jne : a ≠ j) :
      ∃ u : Tile s X Y T i j (i+j), full g (X i) (Y j) (T (i+j)) ∧ u.l ≠ 0 := by
    obtain ⟨⟨u⟩,hu⟩ := get j hj
    obtain ⟨hj1,hj2,_⟩ := hb _ hj
    rw [←he] at hu
    have gy := (mul_eq_zero.mp hu.2.1).resolve_left (r.ny j (by omega) jne.symm)
    have gt := (mul_eq_zero.mp hu.2.2).resolve_left
      (r.nt (i+j) (by omega) (by omega) (by omega))
    exact ⟨u,duo.grow h.geo u.toRow hg (.inr (.inr ⟨gy,gt⟩)),u.nl⟩
  obtain ⟨u,hu,_⟩ := second c hc hac
  obtain ⟨_,hv,_⟩ := second d hd had
  have dd := hb _ hd
  exact u.ny d (by omega) hcd.symm (u.toRow.contains h.geo hg ng hu hv.2.1)

theorem axis {Z : ℕ → Pt} (h : Geo s) (few : Few L s 4)
    (hz : ∀ u < 40, Z u ∈ s) (inj : Set.InjOn Z {u | u < 40})
    (hp : p ∈ C) (np : p ≠ 0) (hnd : ¬∃ q ∈ Q, ∃ l ∈ L, q * l = p)
    (hpz : ∀ u < 40, p (Z u) = 0) (hq : q ∈ C) (hqz : ∀ u < 40, q (Z u) = 0) :
    ∃ c : ℝ, c • p = q := by
  let z := (Finset.range 40).image Z
  have hsub : z ⊆ s := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hz _ (Finset.mem_range.mp hi)
  have hc : z.card = 40 := by
    rw [show z = _ from rfl, Finset.card_image_of_injOn (inj.mono (fun _ => Finset.mem_range.mp)),
      Finset.card_range]
  apply uniqueThrough (h.sub hsub) (few.sub hsub) (by omega) ⟨hp,?_⟩ np hnd ⟨hq,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hpz _ (Finset.mem_range.mp hi)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hqz _ (Finset.mem_range.mp hi)

theorem Patch.recover (h : Patch s X Y T) (hp : p ∈ C) (np : p ≠ 0)
    (hg : Grown p X Y T 40) (hq : q ∈ C)
    (hside : (∀ u < 40, q (X u) = 0) ∨ (∀ u < 40, q (Y u) = 0)) :
    ∃ c : ℝ, c • p = q := by
  rcases hside with hx|hy
  · exact axis h.geo h.few h.xin h.ix hp np (h.clean hg np) hg.1 hq hx
  exact axis h.geo h.few h.yin h.iy hp np (h.clean hg np) hg.2.1 hq hy

end CapCub101

