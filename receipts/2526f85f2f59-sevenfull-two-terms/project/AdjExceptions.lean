import AdjFree
import PermBand
import PermSets

namespace Blockwise
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
variable {n i j a b k : ℕ} {π : P n}

theorem inj_values (π : P n) (x y : Fin n) : (π x).val=(π y).val ↔ x.val=y.val := by
  rw [← Fin.ext_iff,← Fin.ext_iff,π.injective.eq_iff]

theorem mem_freeSet : π ∈ freeSet n ↔ ∀ i ∈ range (n-1), ¬ Hit π i := by simp [freeSet]

theorem simple_free (hn : 4≤n) (hp : Simple π) : π ∈ freeSet n := by
  rw [mem_freeSet]
  intro i _ he
  obtain ⟨x,y,hx,hy,h⟩ := he
  let b := min (π x).val (π y).val
  have hl : band π i b 2 := by
    intro z
    have := inj_values π z x
    have := inj_values π z y
    unfold b
    omega
  have := simple_band hp (by omega : i+2≤n) (by unfold b;omega : b+2≤n) hl
  omega

theorem simple_corners (hn : 4≤n) (hp : Simple π) : π ∈ cornersFree n := by
  refine mem_filter.mpr ⟨simple_free hn hp,?_⟩
  intro x hx
  by_contra! h
  let a := if x.val=0 then 1 else 0
  let b := if (π x).val=0 then 1 else 0
  have hl : band π a b (n-1) := by
    intro y
    have := inj_values π y x
    unfold a b
    split_ifs <;> omega
  have := simple_band hp (by unfold a;split <;> omega : a+(n-1)≤n)
    (by unfold b;split <;> omega : b+(n-1)≤n) hl
  omega

theorem free_sep (hp : π ∈ freeSet n) (x y : Fin n) (h : x.val+1=y.val) :
    (π x).val+1 < (π y).val ∨ (π y).val+1 < (π x).val := by
  have hs := mem_freeSet.mp hp x.val (mem_range.mpr (by omega))
  have he := inj_values π x y
  by_contra! hh
  exact hs ⟨x,y,rfl,h.symm,by omega⟩

theorem no_short_band (hp : π ∈ freeSet n) (hk : 2≤k) (hk' : k≤3)
    (ha : a+k≤n) (h : band π a b k) : False := by
  let x : Fin n := ⟨a,by omega⟩
  let y : Fin n := ⟨a+1,by omega⟩
  have hx := (h x).mp (by simp [x];omega)
  have hy := (h y).mp (by simp [y];omega)
  have hs := free_sep hp x y rfl
  have he : k=3 := by omega
  let z : Fin n := ⟨a+2,by omega⟩
  have hz := (h z).mp (by simp [z];omega)
  have hs' := free_sep hp y z rfl
  have hn : (π x).val ≠ (π z).val := by rw [ne_eq,inj_values];simp [x,z]
  omega

theorem no_long_band (hn : 10≤n) (hp : π ∈ cornersFree n) (hk : n-2≤k) (hk' : k<n)
    (ha : a+k≤n) (hb : b+k≤n) (h : band π a b k) : False := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨n-1,by omega⟩
  obtain ⟨hf,hc⟩ := mem_filter.mp hp
  have hx := hc x (by simp [x])
  have hy := hc y (by simp [y];omega)
  have xi := h x
  have yi := h y
  have eqx : x.val=0 := rfl
  have eqy : y.val=n-1 := rfl
  have he := inj_values π x y
  by_cases e : a=0
  · let z : Fin n := ⟨n-2,by omega⟩
    have hz := h z
    have eqz : z.val=n-2 := rfl
    have hs := free_sep hf z y (by omega)
    omega
  by_cases f : a=1
  · omega
  let z : Fin n := ⟨1,by omega⟩
  have hz := h z
  have eqz : z.val=1 := rfl
  have hs := free_sep hf x z rfl
  omega

theorem corner_exceptions (hn : 10≤n) (hp : π ∈ cornersFree n) (hs : π ∉ simples n) :
    π ∈ broad n := by
  rw [mem_simples,Simple] at hs
  push Not at hs
  obtain ⟨k,hk,hk',he⟩ := hs
  obtain ⟨a,b,ha,hb,h⟩ := band_of_mem he
  have hl : 4≤k := by
    by_contra! hh
    exact no_short_band (mem_filter.mp hp).1 hk (by omega) ha h
  have hu : k≤n-3 := by
    by_contra! hh
    exact no_long_band hn hp (by omega) hk' ha hb h
  exact mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hl,hu⟩,he⟩

theorem simple_error :
    ∀ᶠ n : ℕ in atTop, 0 ≤ ((cornersFree n).card:ℝ) - (simples n).card ∧
    (n:ℝ)^2 * (((cornersFree n).card:ℝ) - (simples n).card) ≤ 5376*(n.factorial:ℝ) := by
  filter_upwards [eventually_ge_atTop 10] with n hn
  have hs : simples n ⊆ cornersFree n :=
    fun _ h => simple_corners (by omega) (mem_simples.mp h)
  have he : cornersFree n \ simples n ⊆ broad n := by
    intro π hp
    exact corner_exceptions hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  have hh := (Nat.mul_le_mul_left (n^2) (card_le_card he)).trans (broad_bound _ hn)
  have hle := card_le_card hs
  rw [card_sdiff_of_subset hs] at hh
  rw [← Nat.cast_sub hle]
  exact ⟨by positivity,by exact_mod_cast hh⟩

#print axioms simple_error
end
end Blockwise

