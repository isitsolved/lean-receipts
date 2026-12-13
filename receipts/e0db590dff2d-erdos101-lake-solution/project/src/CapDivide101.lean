import CapVan101

noncomputable section
namespace CapCub101
open Classical Module
set_option maxHeartbeats 900000

variable {W Z : Space} {s t : Finset Pt} {p q l : Form} {x y : Pt}


theorem lineThrough (x y : Pt) : ∃ l ∈ L, l ≠ 0 ∧ l x = 0 ∧ l y = 0 := by
  obtain ⟨l,hl,hn⟩ := through L {x,y} (by
    rw [dimL]
    exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp))
  exact ⟨l,hl.1,hn,hl.2 _ (by simp),hl.2 _ (by simp)⟩

theorem cutpair {n : ℕ} (few : Few L s 2) (h : s.card = n + 2) (hn : 0 < n)
    (hx : x ∈ s) :
    ∃ t ⊆ s, x ∈ t ∧ t.card = n ∧ ∃ l ∈ L, l x ≠ 0 ∧ ∀ y ∈ s, y ∉ t → l y = 0 := by
  obtain ⟨u,hu,hu'⟩ := Finset.exists_subset_card_eq
    (show 2 ≤ (s.erase x).card by rw [Finset.card_erase_of_mem hx,h]; omega)
  have hus : u ⊆ s := hu.trans (Finset.erase_subset _ _)
  have hxu : x ∉ u := fun hh => (Finset.mem_erase.mp (hu hh)).1 rfl
  obtain ⟨l,hl,hnl⟩ := through L u (by rw [hu',dimL]; decide)
  have hn' : l x ≠ 0 := by
    intro he
    have hcard := few (insert x u) (Finset.insert_subset hx hus) l
      ⟨hl.1,fun y hy => by
        rcases Finset.mem_insert.mp hy with hxy|hy'
        · exact hxy ▸ he
        exact hl.2 _ hy'⟩ hnl
    rw [Finset.card_insert_of_notMem hxu,hu'] at hcard
    omega
  refine ⟨s \ u, Finset.sdiff_subset,Finset.mem_sdiff.mpr ⟨hx,hxu⟩,?_,l,hl.1,hn',?_⟩
  · rw [Finset.card_sdiff_of_subset hus,hu',h]
    omega
  intro y hy hyu
  exact hl.2 y (by_contra fun hny => hyu (Finset.mem_sdiff.mpr ⟨hy,hny⟩))

theorem seven (few : Few L s 2) (hc : s.card = 7) : separates C s := by
  intro x hx
  obtain ⟨t,ht,hxt,nt,l₁,h₁,n₁,z₁⟩ := cutpair (n:=5) few hc (by decide) hx
  obtain ⟨u,hu,hxu,nu,l₂,h₂,n₂,z₂⟩ := cutpair (n:=3) (few.sub ht) nt (by decide) hxt
  obtain ⟨v,_,hxv,nv,l₃,h₃,n₃,z₃⟩ := cutpair (n:=1) ((few.sub ht).sub hu) nu (by decide) hxu
  refine ⟨l₁*l₂*l₃,mulQ (mulL h₁ h₂) h₃,mul_ne_zero (mul_ne_zero n₁ n₂) n₃,
    fun y hy hyx => ?_⟩
  by_cases ht' : y ∈ t
  · by_cases hu' : y ∈ u
    · have hny : y ∉ v := fun hyv =>
        hyx (Finset.card_le_one.mp nv.le _ hyv _ hxv)
      simp [z₃ _ hu' hny]
    simp [z₂ _ ht' hu']
  simp [z₁ _ hy ht']

theorem linethird (h : Geo s) (hc : s.card = 2)
    (hl : l ∈ van L s) (hn : l ≠ 0) (h0 : l x = 0)
    (hp : p ∈ van L s) : p x = 0 := by
  have hd := sep_dim (two h hc)
  rw [hc,dimL] at hd
  obtain ⟨c,rfl⟩ := dictated (by omega) hl hn hp
  simp [h0]

theorem divide [FiniteDimensional ℝ W] (Z : Space) {w : Form} (h : separates W s)
    (hd : finrank ℝ W ≤ s.card + finrank ℝ Z)
    (hz : ∀ x ∈ s, w x = 0)
    (ht : ∀ g ∈ Z, w * g ∈ W)
    (hn : ∀ g ∈ Z, g ≠ 0 → w * g ≠ 0)
    (hp : p ∈ van W s) : ∃ g ∈ Z, w * g = p := by
  have hs : mixed w Z ≤ van W s := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_mixed.mp hf
    exact ⟨ht _ hg,fun x hx => by simp [hz x hx]⟩
  have he := Submodule.eq_of_le_of_finrank_le hs (by
    rw [dim_mix hn]
    have := sep_dim h
    omega)
  exact mem_mixed.mp (he.symm ▸ hp)

theorem factorL (h : Geo s) (hc : s.card = 3) (hl : l ∈ van L s) (hn : l ≠ 0)
    (hp : p ∈ van Q s) : ∃ g ∈ L, l * g = p :=
  divide L (three h hc) (by rw [dimQ,dimL,hc]) hl.2
    (fun _ hg => mulL hl.1 hg) (fun _ hg => noZeroL hl.1 hg hn) hp

theorem factorQ (h : Geo s) (hc : s.card = 4) (hl : l ∈ van L s) (hn : l ≠ 0)
    (hp : p ∈ van C s) : ∃ g ∈ Q, l * g = p :=
  divide Q (four h hc) (by rw [dimQ,dimC,hc]) hl.2
    (fun _ hg => by rw [mul_comm]; exact mulQ hg hl.1)
    (fun _ hg hng => by rw [mul_comm]; exact noZeroQ hg hl.1 hng hn) hp

theorem factorC (h : Few L s 2) (hc : s.card = 7) (hq : q ∈ van Q s) (hn : q ≠ 0)
    (hp : p ∈ van C s) : ∃ g ∈ L, q * g = p :=
  divide L (seven h hc) (by rw [dimL,dimC,hc]) hq.2
    (fun _ hg => mulQ hq.1 hg) (fun _ hg => noZeroQ hq.1 hg hn) hp

theorem fewQ (h : Geo s) (fourMax : Few L s 4)
    (hc : p ∈ van C s)
    (hdeg : ¬∃ q ∈ Q, ∃ l ∈ L, q * l = p) : Few Q s 8 := by
  intro t ht q hq nq
  by_contra! big
  have few : Few L t 2 := by
    intro u hu l hl nl
    by_contra! tooMany
    obtain ⟨v,hv,cv⟩ := Finset.exists_subset_card_eq (show 3 ≤ u.card from tooMany)
    have hvt := hv.trans hu
    obtain ⟨g,hg,rfl⟩ := factorL (h.sub (hvt.trans ht)) cv (van_anti hv hl) nl
      (van_anti hvt hq)
    have ng : g ≠ 0 := fun e => nq (by rw [e,mul_zero])
    exact big.not_ge ((fourMax.sub ht).product (fourMax.sub ht) hl.1 nl hg ng hq.2)
  obtain ⟨u,hu,cu⟩ := Finset.exists_subset_card_eq (show 7 ≤ t.card by omega)
  obtain ⟨g,hg,he⟩ := factorC (few.sub hu) cu (van_anti hu hq) nq
    (van_anti (hu.trans ht) hc)
  exact hdeg ⟨q,hq.1,g,hg,he⟩

end CapCub101

