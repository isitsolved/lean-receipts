import QuarticBasic

namespace QuarticGreedy

open Finset

private def twice (S : Finset ℕ) := S.image (fun r => 2*r)

private theorem mem_twice {S : Finset ℕ} {v : ℕ} :
    v ∈ twice S ↔ ∃ r ∈ S, 2*r = v := mem_image

private theorem sum_twice (s : Finset ℕ) :
    (∑ v ∈ twice s, v^4) = 16*∑ r ∈ s,r^4 := by
  unfold twice
  rw [Finset.sum_image (by intro i _ j _ h; dsimp at h; omega),Finset.mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

theorem rep_digit {s : Finset ℕ} {q : ℕ} (hs : s ⊆ seeds) (hq : Rep q) :
    Rep ((∑ u ∈ s,u^4)+16*q) := by
  obtain ⟨t,ht,rfl⟩ := hq
  have hd : Disjoint s (twice t) := by
    apply Finset.disjoint_left.mpr
    intro r hr hd
    obtain ⟨u,_,rfl⟩ := mem_twice.mp hd
    have := seed_odd (hs hr)
    omega
  refine ⟨s ∪ twice t,?_,by rw [sum_union hd,sum_twice]⟩
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · exact seed_root (hs hv)
  · obtain ⟨r,hr,rfl⟩ := mem_twice.mp hv
    exact double_root (ht _ hr)

theorem pow_four_mod (r : ℕ) : r^4%16 = r%2 := by
  have h : r%2=r%16%2 := by omega
  rw [h,Nat.pow_mod]
  have hh := Nat.mod_lt r (by decide : 0<16)
  generalize hq : r%16 = q at *
  interval_cases q <;> decide

private theorem sum_mod_odd (S : Finset ℕ) :
    (∑ r ∈ S,r^4)%16 = (S.filter (fun r => r%2=1)).card%16 := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,Nat.add_mod,pow_four_mod,ih,filter_insert]
    by_cases h : a%2=1
    · simp only [h, if_true,card_insert_of_notMem (by simpa [ha] : a ∉ s.filter (fun r => r%2=1))]
      omega
    · have hz : a%2=0 := by omega
      simp [h,hz]

/-- Even target fourth powers can only use even roots in an admissible representation. -/
theorem small_double (x : ℕ) : SmallRep (2*x) ↔ SmallRep x := by
  constructor
  · rintro ⟨s,hs,he⟩
    have bound : (s.filter (fun r => r%2=1)).card ≤ 12 := by
      have hh : (s.filter (fun r => r%2=1)) ⊆ seeds := by
        intro r hr
        obtain ⟨hr,ho⟩ := mem_filter.mp hr
        exact root_odd_seed (hs r hr).1 ho
      exact (card_le_card hh).trans (by decide)
    have hc := sum_mod_odd s
    rw [he,pow_four_mod] at hc
    have hempty : s.filter (fun r => r%2=1) = ∅ := card_eq_zero.mp (by omega)
    have ev (r : ℕ) (hr : r ∈ s) : 2*(r/2)=r := by
      by_contra! h
      have hh : r ∈ s.filter (fun r => r%2=1) := mem_filter.mpr ⟨hr,by omega⟩
      simp [hempty] at hh
    let t := s.image (fun r => r/2)
    have ht : twice t = s := by
      ext r
      constructor
      · intro hr
        obtain ⟨z,hz,rfl⟩ := mem_twice.mp hr
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
        rwa [ev a ha]
      · intro hr
        exact mem_twice.mpr ⟨r/2,mem_image_of_mem _ hr,ev r hr⟩
    refine ⟨t,?_,?_⟩
    · intro z hz
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
      refine ⟨halve_root ((ev r hr).symm ▸ (hs r hr).1),?_⟩
      have := (hs r hr).2
      omega
    · have hh := sum_twice t
      rw [ht,he] at hh
      nlinarith only [hh]
  · rintro ⟨s,hs,he⟩
    refine ⟨twice s,?_,?_⟩
    · intro r hr
      obtain ⟨a,ha,rfl⟩ := mem_twice.mp hr
      exact ⟨double_root (hs a ha).1,by have := (hs a ha).2; omega⟩
    · rw [sum_twice,he]
      ring

theorem small_of_rep_of_not_root {x : ℕ} (hr : Rep (x^4)) (hx : ¬ Root x) : SmallRep x := by
  obtain ⟨s,hs,he⟩ := hr
  refine ⟨s,fun r hr => ⟨hs r hr,?_⟩,he⟩
  have hle : r^4 ≤ x^4 := he ▸ Finset.single_le_sum (f:=fun r : ℕ => r^4) (fun _ _ => Nat.zero_le _) hr
  have hle' : r ≤ x := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp hle
  exact lt_of_le_of_ne hle' (fun h => hx (h ▸ hs r hr))

end QuarticGreedy
