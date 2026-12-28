import Permutations

namespace Blockwise
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 700000
variable {n j k : ℕ}

def band (π : P n) (a b l : ℕ) : Prop :=
  ∀ x : Fin n, a ≤ x.val ∧ x.val < a+l ↔ b ≤ (π x).val ∧ (π x).val < b+l

theorem win {l : ℕ} (hl : l ≤ n) (a : Fin (n-l+1)) (x : Fin n) :
    x ∈ window hl a ↔ a.val ≤ x.val ∧ x.val < a.val+l := by
  constructor
  · intro h
    obtain ⟨t,_,rfl⟩ := mem_map.mp h
    change a.val ≤ a.val+t.val ∧ a.val+t.val < a.val+l
    omega
  · rintro ⟨h₁,h₂⟩
    refine mem_map.mpr ⟨⟨x.val-a.val,by omega⟩,mem_univ _,Fin.ext ?_⟩
    change a.val+(x.val-a.val) = x.val
    omega

theorem image_perm (π : P n) (s : Finset (Fin n)) (x : Fin n) :
    π x ∈ s.image π ↔ x ∈ s := by
  refine ⟨fun h => ?_,mem_image_of_mem π⟩
  obtain ⟨y,hy,he⟩ := mem_image.mp h
  exact π.injective he ▸ hy

theorem window_eq {π : P n} {a b l r : ℕ} (ha : a+l ≤ n) (hb : b+r ≤ n)
    (h : ∀ x : Fin n, a ≤ x.val ∧ x.val < a+l ↔ b ≤ (π x).val ∧ (π x).val < b+r) :
    (window (show l ≤ n by omega) ⟨a,by omega⟩).image π =
      window (show r ≤ n by omega) ⟨b,by omega⟩ := by
  ext y
  obtain ⟨x,rfl⟩ := π.surjective y
  rw [image_perm,win,win]
  exact h x

theorem band_len {π : P n} {a b l r : ℕ} (ha : a+l ≤ n) (hb : b+r ≤ n)
    (h : ∀ x : Fin n, a ≤ x.val ∧ x.val < a+l ↔ b ≤ (π x).val ∧ (π x).val < b+r) :
    l = r := by
  have he := congrArg Finset.card (window_eq ha hb h)
  rwa [card_image_of_injective _ π.injective,card_window,card_window] at he

theorem band_mem {π : P n} {a b l : ℕ} (ha : a+l ≤ n) (hb : b+l ≤ n)
    (h : band π a b l) : π ∈ intervals n l := by
  rw [intervals,dif_pos (show l ≤ n by omega)]
  exact mem_biUnion.mpr ⟨⟨a,by omega⟩,mem_univ _,mem_biUnion.mpr
    ⟨⟨b,by omega⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,window_eq ha hb h⟩⟩⟩

theorem band_of_mem {π : P n} {l : ℕ} (h : π ∈ intervals n l) :
    ∃ a b, a+l ≤ n ∧ b+l ≤ n ∧ band π a b l := by
  unfold intervals at h
  split at h
  · obtain ⟨a,_,h⟩ := mem_biUnion.mp h
    obtain ⟨b,_,h⟩ := mem_biUnion.mp h
    refine ⟨a.val,b.val,by omega,by omega,fun x => ?_⟩
    have he := (mem_filter.mp h).2
    rw [←win (show l ≤ n by omega) a,←win (show l ≤ n by omega) b,←he,
      image_perm]
  · simp at h

theorem simple_band {π : P n} {a b l : ℕ} (hs : Simple π)
    (ha : a+l ≤ n) (hb : b+l ≤ n) (h : band π a b l) : l ≤ 1 ∨ l = n := by
  by_contra! hh
  exact hs l (by omega) (by omega) (band_mem ha hb h)

/-- Collapse k consecutive positions starting at i to i. -/
def pin (i k x : ℕ) := if x < i then x else if x < i+k then i else x-(k-1)
def liftAt (i k t : ℕ) := if t ≤ i then t else t+(k-1)
theorem pin_mono (i k : ℕ) {x y : ℕ} (h : x ≤ y) : pin i k x ≤ pin i k y := by
  unfold pin
  split_ifs <;> omega
theorem pin_lift (i k t : ℕ) (hk : 0 < k) : pin i k (liftAt i k t) = t := by
  unfold pin liftAt
  split_ifs <;> omega



def collapse (size : n+1 = j+k) (hk : 0 < k) (i : Fin j) (x : Fin n) : Fin j :=
  ⟨pin i.val k x.val,by unfold pin; split_ifs <;> omega⟩
def loc (size : n+1 = j+k) (hk : 0 < k) (i t : Fin j) : Fin n :=
  ⟨liftAt i.val k t.val,by unfold liftAt; split_ifs <;> omega⟩

variable (size : n+1 = j+k) (hk : 0 < k)
include size hk
@[simp] theorem collapse_loc (i t : Fin j) : collapse size hk i (loc size hk i t) = t :=
  Fin.ext (pin_lift i.val k t.val hk)
theorem collapsed (i : Fin j) (x : Fin n) :
    collapse size hk i x = i ↔ i.val ≤ x.val ∧ x.val < i.val+k := by
  rw [Fin.ext_iff]
  change pin i.val k x.val = i.val ↔ _
  unfold pin
  split_ifs <;> omega

theorem loc_collapsed (i : Fin j) (x : Fin n) (h : collapse size hk i x ≠ i) :
    loc size hk i (collapse size hk i x) = x := by
  rw [ne_eq,collapsed] at h
  apply Fin.ext
  change liftAt i.val k (pin i.val k x.val) = x.val
  unfold liftAt pin
  split_ifs <;> omega

theorem pin_range (i : Fin j) (s e : ℕ) (hse : s ≤ e) (he : e < n) (t : Fin j) :
    (pin i.val k s ≤ t.val ∧ t.val ≤ pin i.val k e) ↔
    ∃ x : Fin n, s ≤ x.val ∧ x.val ≤ e ∧ collapse size hk i x = t := by
  constructor
  · rintro ⟨h₁,h₂⟩
    let x := max s (min e (loc size hk i t).val)
    have hx : x ≤ e := max_le hse (min_le_left _ _)
    refine ⟨⟨x,by omega⟩,le_max_left _ _,hx,Fin.ext ?_⟩
    change pin i.val k x = t.val
    have ht : pin i.val k (loc size hk i t).val = t.val := pin_lift _ _ _ hk
    unfold x
    rcases le_total (loc size hk i t).val s with hl | hl
    · rw [max_eq_left ((min_le_right _ _).trans hl)]
      have hh := pin_mono i.val k hl
      omega
    · rcases le_total e (loc size hk i t).val with hr | hr
      · rw [min_eq_left hr,max_eq_right hse]
        have hh := pin_mono i.val k hr
        omega
      · rw [min_eq_right hr,max_eq_right hl,ht]
  · rintro ⟨x,h₁,h₂,rfl⟩
    exact ⟨pin_mono _ _ h₁,pin_mono _ _ h₂⟩
end
end Blockwise


