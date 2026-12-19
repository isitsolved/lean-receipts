import Frankl78.EightFibreV54
namespace Frankl78.Eight54
set_option maxHeartbeats 1400000

theorem pass77 {h j g t p s z y i l : ℕ}
    (hh : 22≤h) (hh29 : h≤29) (hj : 2≤j) (hg : 5≤g)
    (ht : 2≤t) (ht4 : 4≤j → 4≤t) (hs : h+j+g+t=39)
    (hp : (j=2 ∧ p≤2*t) ∨ (3≤j ∧ p≤3*t) ∨ (j=4 ∧ p+6≤4*t ∧ 4≤s))
    (hz : 38+t≤z+p) (hy : y+z+h=77) (hs4 : 4≤s → 15≤i)
    (hs3 : 3≤s → 7≤i) (hs2 : j=4 → 2≤s → 5≤i)
    (hl : l=max g (t+1)) (hi : y+l≤g+i*l) (hw : 2*p≤j*t+s*t)
    (hi2 : 2≤i) (hi3 : 29≤h → 3≤i) :
    ∃ w, (∀ x≤l,Slope w z x) ∧ ∀ m : ℕ, 6≤m → m≤8 →
      10*(if m=8 then 259-2*h-min (h-18) (z-20) else if m=7 then 221-h else 193-h) +
         130 < 40*z + 10*m + w*y + i*(10*m-w) := by
  have h3 : j=3 → 5*t<2*p → 7≤i := by
    intro hj3 hp
    apply hs3
    by_cases h : 3≤s
    · exact h
    clear ht4 hs4 hi3 hs2 hs3 hl
    have := Nat.mul_le_mul_right t (show s≤2 by omega)
    rw [hj3] at hw
    omega
  have h4 : j=4 → 5*t<2*p → 5≤i := by
    intro hj4 hp
    apply hs2 hj4
    by_cases h : 2≤s
    · exact h
    clear ht4 hs4 hi3 hs2 hs3 hl
    have := Nat.mul_le_mul_right t (show s≤1 by omega)
    rw [hj4] at hw
    omega
  clear hs2 hs3 hw
  have hi4 : i≤3 → y≤g+2*l := by
    intro h
    clear h3 h4 ht4 hs4 hi3 hp hl
    have := Nat.mul_le_mul_right l h
    omega
  have hi5 : i≤4 → y≤g+3*l := by
    intro h
    clear h3 h4 ht4 hs4 hi3 hp hl
    have := Nat.mul_le_mul_right l h
    omega
  have hi3' : i≤2 → y≤g+l := by
    intro h
    clear h3 h4 ht4 hs4 hi3 hp hl
    have := Nat.mul_le_mul_right l h
    omega
  clear hi
  have hz20 : 20≤z := by
    clear h3 h4 hi3 hi4 hi5 hi3' hs4 hl; omega
  by_cases hsmall : z≤21 ∨ z≤23 ∧ l≥10
  · have hs' : l≤10 ∧ h=22 ∧ 7≤i := by
      clear hi3 hi4 hi5 hi3'
      rcases hp with ⟨h2,hp⟩|⟨hj3,hp⟩|⟨h4,hp,h4s⟩
      · clear h3 h4 hs4 ht4; omega
      · clear hs4; omega
      clear h3;have := hs4 h4s; omega
    clear h3 h4 hp ht4 hs4 hi3 hi4 hi5 hi3' hsmall hl
    refine ⟨31,fun x hx => Or.inl ⟨rfl,hz20,by omega⟩,?_⟩
    intro m hm hm'
    interval_cases m <;> norm_num <;> omega
  by_cases h27 : z≤27
  · have hs' : l≤10 ∧ h≤25 ∧ 4≤i ∧ (i≤4 → 25≤z) ∧ (h=25 → 7≤i) ∧ (z=22 → h≤23) := by
      clear hi3 hi3'
      have hl10 : l≤10 ∧ h≤25 := by
        clear h3 h4 hs4 hi4 hi5 hsmall;omega
      refine ⟨hl10.1,hl10.2,?_,?_,?_,?_⟩
      · by_contra! h
        have := hi4 (by omega)
        clear h3 h4 hi4 hi5 hs4 hsmall; omega
      · intro h; have := hi5 h
        clear hi4 hi5 hsmall
        have h7 : j=3 → 2*p≤5*t := by intro h;by_contra! H;have := h3 h H;omega
        have h5 : j=4 → 2*p≤5*t := by intro h;by_contra! H;have := h4 h H;omega
        clear h3 h4
        rcases hp with ⟨h2,hp⟩|⟨hj3,hp⟩|⟨h4,hp,h4s⟩ <;> omega
      · intro h
        clear hi4 hi5 hl hsmall
        rcases hp with ⟨h2,hp⟩|⟨hj3,hp⟩|⟨h4,hp,h4s⟩ <;> omega
      clear h3 h4 hi4 hi5 hl hsmall; omega
    clear h3 h4 hp ht4 hs4 hi3 hi4 hi5 hi3' hl
    refine ⟨33,fun x hx=>Or.inr (Or.inl ⟨rfl,by omega⟩),?_⟩
    intro m hm hm'
    interval_cases m <;> norm_num <;> omega
  clear h3 h4 hs4 hi4 hi5 hsmall
  by_cases hbig : 4*l+3≤z
  · refine ⟨40,fun x hx=>Or.inr (Or.inr (Or.inr ⟨rfl,by omega⟩)),?_⟩
    clear hp ht4 hi3' hl
    intro m hm hm'
    interval_cases m <;> norm_num <;> omega
  have hl' : l≤13 ∧ (12≤l → 34≤z) ∧ (13≤l → 36≤z) := by omega
  have hb : h≤26 ∧ (i≤2 → h+8≤z) := by
    refine ⟨by omega,?_⟩
    intro h
    have := hi3' h
    omega
  refine ⟨35,fun x hx=>Or.inr (Or.inr (Or.inl ⟨rfl,by omega⟩)),?_⟩
  clear hp ht4 hi3' hl hl'
  intro m hm hm'
  interval_cases m <;> norm_num <;> omega

#print axioms pass77
end Frankl78.Eight54
