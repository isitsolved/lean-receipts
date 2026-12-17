import ThreeTable
namespace H17Proof

theorem choose411 {A : Finset ℕ} {u : ℤ} (x y z : ℕ)
    (test : pass411 x y z = true)
    (hx : 5 ≤ (bucket A u x).card)
    (hy : 1 ≤ (bucket A u y).card)
    (hz : 1 ≤ (bucket A u z).card) : Goal A := by
  apply fourOK_sound x y z (pass411_sound _ _ _ test) A u
  intro i
  fin_cases i
  · exact hx
  · change 3 < (bucket A u x).card
    omega
  · change 2 < (bucket A u x).card
    omega
  · change 0 < (bucket A u x).card
    omega
  · exact hy
  · exact hz

theorem tripleNormalized {A : Finset ℕ} {u : ℤ} (x y : ℕ)
    (xp : 3 ≤ x) (xq : x ≤ 63) (xo : x%2 = 1)
    (yp : 3 ≤ y) (yq : y ≤ 63) (yo : y%2 = 1) (ne : x ≠ y)
    (le : (bucket A u 1).card ≤ 8)
    (ab : (bucket A u x).card ≤ (bucket A u 1).card)
    (bc : (bucket A u y).card ≤ (bucket A u x).card)
    (sum : (bucket A u 1).card + (bucket A u x).card + (bucket A u y).card = 17) :
    Goal A := by
  let i : Fin 31 := ⟨(x-3)/2,by omega⟩
  let j : Fin 31 := ⟨(y-3)/2,by omega⟩
  have h := splitComplete i j
  rw [show 2*i.val+3=x by dsimp [i]; omega,show 2*j.val+3=y by dsimp [j]; omega] at h
  simp only [classSplit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    List.contains_iff_mem] at h
  have one : (↑(1 : ℕ) : ℤ) = 1 := rfl
  rcases h with ((e|p)|p)|⟨p,mem⟩
  · contradiction
  · exact choose411 (A:=A) (u:=u) 1 x y p (by rw [one]; omega) (by omega) (by omega)
  · exact choose411 (A:=A) (u:=u) x 1 y p (by omega) (by rw [one]; omega) (by omega)
  by_cases large : 5 ≤ (bucket A u y).card
  · exact choose411 (A:=A) (u:=u) y 1 x p large (by rw [one]; omega) (by omega)
  have counts : ((bucket A u 1).card,(bucket A u x).card,(bucket A u y).card) ∈ threeCounts := by
    simp [threeCounts]
    omega
  have row : [(1,(bucket A u 1).card),(↑x,(bucket A u x).card),(↑y,(bucket A u y).card)] ∈
      threeTable := List.mem_flatMap.mpr ⟨(x,y),mem,List.mem_map.mpr ⟨_,counts,rfl⟩⟩
  apply threeSolved _ row A u
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl <;> exact le_rfl

#print axioms tripleNormalized
end H17Proof

