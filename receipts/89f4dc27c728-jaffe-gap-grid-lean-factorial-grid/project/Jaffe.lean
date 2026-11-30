import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorial.Basic

namespace Jaffe

def PrimitiveRep (a b n : ℕ) : Prop :=
  ∃ x y : ℕ, a * x + b * y = n ∧ x.Coprime y

theorem parametrize {a b u v x y : ℕ} (hab : a.Coprime b) (hu : u < b)
    (he : a*x + b*y = a*u + b*v) : ∃ t, x = u+b*t ∧ y+a*t=v := by
  have h : a*x ≡ a*u [MOD b] := by
    simpa [Nat.ModEq, Nat.add_mod] using congrArg (· % b) he
  have hx : x % b = u := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hu] using h.cancel_left_of_coprime hab.symm
  refine ⟨x/b, ?_, ?_⟩
  · simpa [hx] using (Nat.mod_add_div x b).symm
  · have hh := Nat.mod_add_div x b
    rw [hx] at hh
    have h1 : b*(y+a*(x/b)) = b*v := by
      have hh' : a*x = a*u+a*(b*(x/b)) := by conv_lhs => rw [← hh, Nat.mul_add]
      rw [hh'] at he
      nlinarith only [he]
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1

theorem gap_of_check {a b u v : ℕ} (hab : a.Coprime b) (ha : 0 < a) (hu : u < b)
    (h : ∀ t : Fin (v/a+1), ¬ (u+b*t.val).Coprime (v-a*t.val)) :
    ¬ PrimitiveRep a b (a*u+b*v) := by
  rintro ⟨x,y,he,hc⟩
  obtain ⟨t, hx, hy⟩ := parametrize hab hu he
  have ht : t ≤ v/a := (Nat.le_div_iff_mul_le ha).2 (by rw [mul_comm]; omega)
  have hyy : y = v-a*t := by omega
  exact h ⟨t, by omega⟩ (by simpa only [← hx, ← hyy] using hc)

theorem obstruction {a b m M t y u v d : ℕ} (hy : y+a*t=v)
    (hu : u ≡ b*m [MOD M]) (hv : M ∣ v+a*m)
    (hdM : d ∣ M) (hdt : d ∣ m+t) (hd : 1 < d) :
    ¬ (u+b*t).Coprime y := by
  have hx : d ∣ u+b*t := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply ((hu.of_dvd hdM).add_right (b*t)).trans
    rw [← Nat.mul_add]
    exact (dvd_mul_of_dvd_right hdt _).modEq_zero_nat
  have hz : d ∣ y + a*(m+t) := by
    have he : y+a*(m+t)=v+a*m := by rw [← hy]; ring
    rw [he]
    exact hdM.trans hv
  have hdy : d ∣ y := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hdt a)).mpr hz
  intro hc
  have h1 := Nat.dvd_gcd hx hdy
  rw [show (u+b*t).gcd y = 1 from hc] at h1
  have := Nat.dvd_one.mp h1
  omega

private theorem gap_run_point {a b u v M m L : ℕ} (hab : a.Coprime b) (hu : u<b)
    (hvhi : v < (L+1)*a) (hc : u ≡ b*m [MOD M]) (hv : M ∣ v+a*m)
    (run : ∀ t ≤ L, ∃ d, 1<d ∧ d ∣ M ∧ d ∣ m+t) :
    ¬ PrimitiveRep a b (a*u+b*v) := by
  rintro ⟨x,y,he,hxy⟩
  obtain ⟨t,hx,hy⟩ := parametrize hab hu he
  have ht : t < L+1 := by
    by_contra! hf
    have := Nat.mul_le_mul_right a hf
    rw [Nat.mul_comm t a] at this
    omega
  obtain ⟨d,hd,hdM,hdt⟩ := run t (by omega)
  exact obstruction hy hc hv hdM hdt hd (hx ▸ hxy)

private theorem chooseV (lo M w : ℕ) (hM : 0<M) :
    ∃ v, lo ≤ v ∧ v < lo+M ∧ M ∣ v+w := by
  let z := lo+w+(M-1)
  have hz : z % M < M := Nat.mod_lt _ hM
  have hh := Nat.mod_add_div z M
  refine ⟨lo+(M-1)-z%M, by omega, by omega, ?_⟩
  refine ⟨z/M, ?_⟩
  dsimp [z] at *
  omega

theorem gap_of_run {L M m a b : ℕ} (hM : 0<M) (ha : M≤a) (hb : M≤b)
    (hab : a.Coprime b)
    (run : ∀ t ≤ L, ∃ d, 1<d ∧ d ∣ M ∧ d ∣ m+t) :
    ∃ n, L*a*b ≤ n ∧ ¬ PrimitiveRep a b n := by
  obtain ⟨v, vlo, vhi, hv⟩ := chooseV (L*a) M (a*m) hM
  let u := b*m%M
  have hu : u<b := lt_of_lt_of_le (Nat.mod_lt _ hM) hb
  refine ⟨a*u+b*v, ?_, ?_⟩
  · have := Nat.mul_le_mul_left b vlo
    nlinarith only [this, Nat.zero_le (a*u)]
  · apply gap_run_point hab hu (m:=m) (M:=M) (L:=L) _ (Nat.mod_modEq _ _) hv run
    rw [Nat.add_mul, one_mul]
    omega

theorem uniform_gap (L a b : ℕ) (ha : (L+2).factorial ≤ a)
    (hb : (L+2).factorial ≤ b) (hab : a.Coprime b) :
    ∃ n, L*a*b ≤ n ∧ ¬ PrimitiveRep a b n := by
  apply gap_of_run (m := 2) (Nat.factorial_pos _) ha hb hab
  intro t ht
  refine ⟨2+t, by omega, Nat.dvd_factorial (by omega) (by omega), dvd_rfl⟩

/-- A rectangular array of distinct missing values in a prescribed macroscopic strip. -/
theorem gap_grid {L M m a b : ℕ} (hM : 0<M) (hab : a.Coprime b)
    (run : ∀ t ≤ L, ∃ d, 1<d ∧ d ∣ M ∧ d ∣ m+t) :
    ∃ F : Fin (b/M) × Fin (a/M) → ℕ, Function.Injective F ∧
      ∀ z, L*a*b ≤ F z ∧ F z < (L+2)*a*b ∧ M ∣ F z ∧ ¬ PrimitiveRep a b (F z) := by
  obtain ⟨v, vlo, vhi, hv⟩ := chooseV (L*a) M (a*m) hM
  let u := b*m%M
  let U (i : Fin (b/M)) := u+M*i.val
  let V (j : Fin (a/M)) := v+M*j.val
  have bu (i : Fin (b/M)) : U i < b := by
    have h := (Nat.le_div_iff_mul_le hM).mp (show i.val+1 ≤ b/M from i.isLt)
    rw [Nat.add_mul, one_mul, Nat.mul_comm i.val M] at h
    have := Nat.mod_lt (b*m) hM
    dsimp [U,u]; omega
  have bv (j : Fin (a/M)) : V j < (L+1)*a := by
    have h := (Nat.le_div_iff_mul_le hM).mp (show j.val+1 ≤ a/M from j.isLt)
    rw [Nat.add_mul, one_mul, Nat.mul_comm j.val M] at h
    dsimp [V]; rw [Nat.add_mul, one_mul]; omega
  have eu (i : Fin (b/M)) : U i ≡ b*m [MOD M] := by
    simp [U,u,Nat.ModEq,Nat.add_mod]
  have ev (j : Fin (a/M)) : M ∣ V j+a*m := by
    have e : V j+a*m = (v+a*m)+M*j.val := by dsimp [V]; ring
    rw [e]; exact dvd_add hv (dvd_mul_right _ _)
  refine ⟨fun z => a*U z.1+b*V z.2, ?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ he
    change a*U i+b*V j=a*U i'+b*V j' at he
    obtain ⟨t,hx,hy⟩ := parametrize hab (bu i') he
    have ht : t=0 := by
      by_contra! hn
      have hh := Nat.mul_le_mul_left b (show 1≤t by omega)
      have := bu i
      rw [mul_one] at hh
      omega
    simp [ht,U,V] at hx hy
    have hi : i=i' := Fin.ext (by omega)
    have hj : j=j' := Fin.ext (by omega)
    simp [hi,hj]
  · rintro ⟨i,j⟩
    change L*a*b ≤ a*U i+b*V j ∧ a*U i+b*V j < (L+2)*a*b ∧ _
    have hlow := Nat.mul_le_mul_left b (show L*a≤V j by dsimp [V]; omega)
    have ha : 0<a := by have := bv j; by_contra! h; simp [show a=0 by omega] at this
    have hb : 0<b := by have := bu i; omega
    have h1 := Nat.mul_lt_mul_of_pos_left (bu i) ha
    have h2 := Nat.mul_lt_mul_of_pos_left (bv j) hb
    refine ⟨by nlinarith only [hlow, Nat.zero_le (a*U i)], by nlinarith only [h1,h2], ?_,
      gap_run_point hab (bu i) (bv j) (eu i) (ev j) run⟩
    apply Nat.modEq_zero_iff_dvd.mp
    have he := ((eu i).mul_left a).add (Nat.ModEq.refl (b*V j))
    apply he.trans
    have hr : a*(b*m)+b*V j=b*(V j+a*m) := by ring
    rw [hr]
    exact (dvd_mul_of_dvd_right (ev j) b).modEq_zero_nat

theorem factorial_grid (L a b : ℕ) (hab : a.Coprime b) :
    let M := (L+2).factorial
    ∃ F : Fin (b/M) × Fin (a/M) → ℕ, Function.Injective F ∧
      ∀ z, L*a*b ≤ F z ∧ F z < (L+2)*a*b ∧ M ∣ F z ∧ ¬ PrimitiveRep a b (F z) := by
  apply gap_grid (m:=2) (Nat.factorial_pos _) hab
  intro t ht
  exact ⟨2+t, by omega, Nat.dvd_factorial (by omega) (by omega), dvd_rfl⟩

def FourGap (a b : ℕ) : Prop := ∃ n, 4*(a*b-a-b) ≤ n ∧ ¬ PrimitiveRep a b n

private theorem four_of_certificate (a b M m v : ℕ) (hab : a.Coprime b)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hM : 0 < M) (hMb : M ≤ b) (hv : M ∣ v+a*m)
    (hlo : 4*a-4 ≤ v)
    (run : ∀ t : Fin (v/a+1), (v=a*t.val ∧ 0<t.val) ∨ 1 < M.gcd (m+t.val)) :
    FourGap a b := by
  let u := b*m%M
  have hu : u<b := lt_of_lt_of_le (Nat.mod_lt _ hM) hMb
  refine ⟨a*u+b*v, ?_, gap_of_check hab (by omega) hu ?_⟩
  · have hv' := Nat.mul_le_mul_left b hlo
    rw [Nat.mul_sub] at hv'
    have h : b*(4*a) = 4*(a*b) := by ring
    rw [h] at hv'
    omega
  · intro t
    have ht : t.val ≤ v/a := by omega
    have hmul := (Nat.le_div_iff_mul_le (by omega : 0<a)).mp ht
    rw [mul_comm] at hmul
    rcases run t with ⟨he,hp⟩ | hd
    · rw [show v-a*t.val=0 by omega]
      have hbt : b ≤ b*t.val := by simpa using Nat.mul_le_mul_left b hp
      simp [Nat.Coprime]; omega
    · apply obstruction (m:=m) (M:=M) (d:=M.gcd (m+t.val)) (v:=v)
            (by omega) (Nat.mod_modEq _ _) hv (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hd

private theorem four_large {a b : ℕ} (ha : 30≤a) (hb : 30≤b) (hab : a.Coprime b) :
    FourGap a b := by
  obtain ⟨n,hn,hg⟩ := gap_of_run (L:=4) (M:=30) (m:=2) (by decide) ha hb hab (by
    intro t ht
    refine ⟨Nat.gcd 30 (2+t), ?_, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
    interval_cases t <;> decide)
  refine ⟨n, ?_, hg⟩
  rw [Nat.mul_assoc] at hn
  omega

private theorem four_two {b : ℕ} (hb : 2≤b) (hab : Nat.Coprime 2 b) : FourGap 2 b := by
  have ho : b%2=1 := by
    by_contra! h
    have he : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
    have hd : 2 ∣ Nat.gcd 2 b := Nat.dvd_gcd dvd_rfl he
    rw [show Nat.gcd 2 b=1 from hab] at hd
    exact (by decide : ¬ 2 ∣ 1) hd
  refine ⟨2*(b-1)+b*2, by omega, gap_of_check (v:=2) hab (by decide) (by omega) ?_⟩
  intro t
  have ht : t.val < 2 := t.isLt
  rcases (by omega : t.val=0 ∨ t.val=1) with h | h
  · simp only [h, mul_zero, add_zero, Nat.sub_zero]
    intro hc
    have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega : (b-1)%2=0)) (dvd_refl 2)
    rw [show Nat.gcd (b-1) 2=1 from hc] at hd
    exact (by decide : ¬ 2 ∣ 1) hd
  · simp [h, Nat.Coprime]; omega

private def Valid (a b : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 < b ∧ 4*(a*b-a-b) ≤ a*p.1+b*p.2 ∧
    ∀ t : Fin (p.2/a+1), ¬ (p.1+b*t.val).Coprime (p.2-a*t.val)

private instance (a b : ℕ) (p : ℕ × ℕ) : Decidable (Valid a b p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem four_of_small {a b : ℕ} (ha : 0<a) (hab : a.Coprime b) {p : ℕ × ℕ}
    (hp : Valid a b p) : FourGap a b := by
  exact ⟨_, hp.2.1, gap_of_check hab ha hp.1 hp.2.2⟩
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
private def table3 : ℕ → ℕ × ℕ
  | 4 => (0, 5)
  | 5 => (0, 8)
  | 7 => (2, 6)
  | 8 => (4, 6)
  | _ => (0,0)
private theorem checked3 : ∀ j : Fin 10, 3≤j.val → Nat.Coprime 3 j.val → Valid 3 j.val (table3 j.val) := by decide
private theorem bound3 {b : ℕ} (hle : 3≤b) (hab : Nat.Coprime 3 b) : FourGap 3 b := by
  by_cases hb : 10 ≤ b
  · exact four_of_certificate 3 b 10 4 8 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked3 ⟨b,by omega⟩ hle hab)
private def table4 : ℕ → ℕ × ℕ
  | 5 => (4, 10)
  | 7 => (2, 10)
  | 9 => (6, 10)
  | 11 => (4, 10)
  | 13 => (8, 10)
  | 15 => (6, 10)
  | 17 => (10, 10)
  | 19 => (8, 10)
  | 21 => (12, 10)
  | 23 => (10, 10)
  | 25 => (14, 10)
  | 27 => (12, 10)
  | 29 => (16, 10)
  | 31 => (14, 10)
  | 33 => (18, 10)
  | 35 => (16, 10)
  | 37 => (20, 10)
  | 39 => (18, 10)
  | 41 => (22, 10)
  | _ => (0,0)
private theorem checked4 : ∀ j : Fin 42, 4≤j.val → Nat.Coprime 4 j.val → Valid 4 j.val (table4 j.val) := by decide
private theorem bound4 {b : ℕ} (hle : 4≤b) (hab : Nat.Coprime 4 b) : FourGap 4 b := by
  by_cases hb : 42 ≤ b
  · exact four_of_certificate 4 b 42 6 18 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked4 ⟨b,by omega⟩ hle hab)
private def table5 : ℕ → ℕ × ℕ
  | 6 => (0, 13)
  | 7 => (2, 14)
  | 8 => (6, 12)
  | 9 => (0, 14)
  | 11 => (4, 14)
  | 12 => (6, 14)
  | 13 => (12, 10)
  | 14 => (4, 14)
  | 16 => (12, 12)
  | 17 => (4, 14)
  | 18 => (6, 14)
  | 19 => (8, 14)
  | 21 => (14, 12)
  | 22 => (8, 14)
  | 23 => (10, 14)
  | 24 => (6, 14)
  | 26 => (10, 14)
  | 27 => (22, 12)
  | 28 => (8, 14)
  | 29 => (20, 12)
  | _ => (0,0)
private theorem checked5 : ∀ j : Fin 30, 5≤j.val → Nat.Coprime 5 j.val → Valid 5 j.val (table5 j.val) := by decide
private theorem bound5 {b : ℕ} (hle : 5≤b) (hab : Nat.Coprime 5 b) : FourGap 5 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 5 b 30 2 20 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked5 ⟨b,by omega⟩ hle hab)
private def table6 : ℕ → ℕ × ℕ
  | 7 => (2, 18)
  | 11 => (4, 16)
  | 13 => (2, 18)
  | 17 => (8, 16)
  | 19 => (8, 18)
  | 23 => (4, 18)
  | 25 => (8, 18)
  | 29 => (16, 16)
  | 31 => (8, 18)
  | 35 => (20, 16)
  | 37 => (14, 18)
  | 41 => (10, 18)
  | 43 => (14, 18)
  | 47 => (28, 16)
  | 49 => (14, 18)
  | 53 => (32, 16)
  | 55 => (20, 18)
  | 59 => (16, 18)
  | 61 => (20, 18)
  | 65 => (40, 16)
  | 67 => (20, 18)
  | 71 => (44, 16)
  | 73 => (26, 18)
  | 77 => (22, 18)
  | 79 => (26, 18)
  | 83 => (52, 16)
  | 85 => (26, 18)
  | 89 => (56, 16)
  | 91 => (32, 18)
  | 95 => (28, 18)
  | 97 => (32, 18)
  | 101 => (64, 16)
  | 103 => (32, 18)
  | 107 => (68, 16)
  | 109 => (38, 18)
  | _ => (0,0)
private theorem checked6 : ∀ j : Fin 110, 6≤j.val → Nat.Coprime 6 j.val → Valid 6 j.val (table6 j.val) := by decide
private theorem bound6 {b : ℕ} (hle : 6≤b) (hab : Nat.Coprime 6 b) : FourGap 6 b := by
  by_cases hb : 110 ≤ b
  · exact four_of_certificate 6 b 110 32 28 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked6 ⟨b,by omega⟩ hle hab)
private def table7 : ℕ → ℕ × ℕ
  | 8 => (5, 20)
  | 9 => (4, 20)
  | 10 => (8, 16)
  | 11 => (10, 16)
  | 12 => (0, 23)
  | 13 => (9, 21)
  | 15 => (9, 27)
  | 16 => (10, 20)
  | 17 => (16, 16)
  | 18 => (0, 23)
  | 19 => (14, 18)
  | 20 => (12, 27)
  | 22 => (12, 21)
  | 23 => (19, 19)
  | 24 => (0, 23)
  | 25 => (14, 20)
  | 26 => (18, 21)
  | 27 => (12, 20)
  | 29 => (26, 18)
  | 30 => (22, 20)
  | 31 => (24, 18)
  | 32 => (20, 20)
  | 33 => (32, 20)
  | 34 => (18, 20)
  | 36 => (12, 21)
  | 37 => (28, 20)
  | 38 => (36, 21)
  | 39 => (26, 20)
  | 40 => (18, 21)
  | 41 => (24, 20)
  | _ => (0,0)
private theorem checked7 : ∀ j : Fin 42, 7≤j.val → Nat.Coprime 7 j.val → Valid 7 j.val (table7 j.val) := by decide
private theorem bound7 {b : ℕ} (hle : 7≤b) (hab : Nat.Coprime 7 b) : FourGap 7 b := by
  by_cases hb : 42 ≤ b
  · exact four_of_certificate 7 b 42 32 28 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked7 ⟨b,by omega⟩ hle hab)
private def table8 : ℕ → ℕ × ℕ
  | 9 => (6, 20)
  | 11 => (10, 20)
  | 13 => (8, 22)
  | 15 => (12, 20)
  | 17 => (11, 22)
  | 19 => (16, 22)
  | 21 => (18, 20)
  | 23 => (22, 20)
  | 25 => (24, 22)
  | 27 => (24, 20)
  | 29 => (20, 22)
  | 31 => (13, 26)
  | 33 => (30, 20)
  | 35 => (34, 20)
  | 37 => (26, 22)
  | 39 => (36, 20)
  | 41 => (40, 20)
  | _ => (0,0)
private theorem checked8 : ∀ j : Fin 42, 8≤j.val → Nat.Coprime 8 j.val → Valid 8 j.val (table8 j.val) := by decide
private theorem bound8 {b : ℕ} (hle : 8≤b) (hab : Nat.Coprime 8 b) : FourGap 8 b := by
  by_cases hb : 42 ≤ b
  · exact four_of_certificate 8 b 42 6 36 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked8 ⟨b,by omega⟩ hle hab)
private def table9 : ℕ → ℕ × ℕ
  | 10 => (8, 24)
  | 11 => (6, 26)
  | 13 => (8, 24)
  | 14 => (12, 22)
  | 16 => (10, 25)
  | 17 => (16, 24)
  | 19 => (14, 24)
  | 20 => (16, 24)
  | 22 => (12, 26)
  | 23 => (22, 24)
  | 25 => (20, 24)
  | 26 => (23, 23)
  | 28 => (22, 24)
  | 29 => (22, 24)
  | _ => (0,0)
private theorem checked9 : ∀ j : Fin 30, 9≤j.val → Nat.Coprime 9 j.val → Valid 9 j.val (table9 j.val) := by decide
private theorem bound9 {b : ℕ} (hle : 9≤b) (hab : Nat.Coprime 9 b) : FourGap 9 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 9 b 30 2 42 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked9 ⟨b,by omega⟩ hle hab)
private def table10 : ℕ → ℕ × ℕ
  | 11 => (6, 27)
  | 13 => (8, 28)
  | 17 => (10, 28)
  | 19 => (14, 28)
  | 21 => (18, 28)
  | 23 => (16, 28)
  | 27 => (18, 28)
  | 29 => (16, 30)
  | _ => (0,0)
private theorem checked10 : ∀ j : Fin 30, 10≤j.val → Nat.Coprime 10 j.val → Valid 10 j.val (table10 j.val) := by decide
private theorem bound10 {b : ℕ} (hle : 10≤b) (hab : Nat.Coprime 10 b) : FourGap 10 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 10 b 30 2 40 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked10 ⟨b,by omega⟩ hle hab)
private def table11 : ℕ → ℕ × ℕ
  | 12 => (0, 37)
  | 13 => (8, 32)
  | 14 => (10, 32)
  | 15 => (0, 38)
  | 16 => (8, 32)
  | 17 => (5, 35)
  | 18 => (16, 28)
  | 19 => (6, 36)
  | 20 => (18, 30)
  | 21 => (12, 32)
  | 23 => (16, 32)
  | 24 => (6, 36)
  | 25 => (20, 32)
  | 26 => (16, 32)
  | 27 => (18, 32)
  | 28 => (20, 32)
  | 29 => (20, 32)
  | 30 => (18, 32)
  | 31 => (2, 38)
  | 32 => (4, 38)
  | 34 => (0, 39)
  | 35 => (22, 32)
  | 36 => (24, 32)
  | 37 => (26, 32)
  | 38 => (12, 36)
  | 39 => (21, 33)
  | 40 => (26, 32)
  | 41 => (28, 32)
  | 42 => (28, 32)
  | 43 => (12, 36)
  | 45 => (30, 32)
  | 46 => (32, 32)
  | 47 => (27, 33)
  | 48 => (6, 38)
  | 49 => (32, 32)
  | 50 => (34, 32)
  | 51 => (44, 30)
  | 52 => (18, 36)
  | 53 => (38, 32)
  | 54 => (36, 32)
  | 56 => (40, 32)
  | 57 => (18, 36)
  | 58 => (40, 32)
  | 59 => (40, 32)
  | 60 => (42, 32)
  | 61 => (44, 32)
  | 62 => (58, 29)
  | 63 => (42, 32)
  | 64 => (8, 38)
  | 65 => (10, 38)
  | _ => (0,0)
private theorem checked11 : ∀ j : Fin 66, 11≤j.val → Nat.Coprime 11 j.val → Valid 11 j.val (table11 j.val) := by decide
private theorem bound11 {b : ℕ} (hle : 11≤b) (hab : Nat.Coprime 11 b) : FourGap 11 b := by
  by_cases hb : 66 ≤ b
  · exact four_of_certificate 11 b 66 8 44 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked11 ⟨b,by omega⟩ hle hab)
private def table12 : ℕ → ℕ × ℕ
  | 13 => (12, 32)
  | 17 => (16, 30)
  | 19 => (16, 32)
  | 23 => (22, 32)
  | 25 => (14, 36)
  | 29 => (16, 36)
  | 31 => (24, 34)
  | 35 => (22, 36)
  | 37 => (7, 42)
  | 41 => (28, 35)
  | _ => (0,0)
private theorem checked12 : ∀ j : Fin 42, 12≤j.val → Nat.Coprime 12 j.val → Valid 12 j.val (table12 j.val) := by decide
private theorem bound12 {b : ℕ} (hle : 12≤b) (hab : Nat.Coprime 12 b) : FourGap 12 b := by
  by_cases hb : 42 ≤ b
  · exact four_of_certificate 12 b 42 6 54 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked12 ⟨b,by omega⟩ hle hab)
private def table13 : ℕ → ℕ × ℕ
  | 14 => (0, 47)
  | 15 => (10, 38)
  | 16 => (14, 34)
  | 17 => (16, 34)
  | 18 => (15, 35)
  | 19 => (16, 38)
  | 20 => (12, 39)
  | 21 => (0, 46)
  | 22 => (20, 34)
  | 23 => (22, 34)
  | 24 => (16, 38)
  | 25 => (24, 34)
  | 27 => (3, 45)
  | 28 => (0, 47)
  | 29 => (28, 34)
  | _ => (0,0)
private theorem checked13 : ∀ j : Fin 30, 13≤j.val → Nat.Coprime 13 j.val → Valid 13 j.val (table13 j.val) := by decide
private theorem bound13 {b : ℕ} (hle : 13≤b) (hab : Nat.Coprime 13 b) : FourGap 13 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 13 b 30 2 64 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked13 ⟨b,by omega⟩ hle hab)
private def table14 : ℕ → ℕ × ℕ
  | 15 => (12, 38)
  | 17 => (16, 36)
  | 19 => (16, 42)
  | 23 => (19, 38)
  | 25 => (5, 50)
  | 27 => (24, 38)
  | 29 => (28, 38)
  | _ => (0,0)
private theorem checked14 : ∀ j : Fin 30, 14≤j.val → Nat.Coprime 14 j.val → Valid 14 j.val (table14 j.val) := by decide
private theorem bound14 {b : ℕ} (hle : 14≤b) (hab : Nat.Coprime 14 b) : FourGap 14 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 14 b 30 2 62 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked14 ⟨b,by omega⟩ hle hab)
private def table15 : ℕ → ℕ × ℕ
  | 16 => (14, 40)
  | 17 => (4, 50)
  | 19 => (14, 42)
  | 22 => (20, 42)
  | 23 => (22, 40)
  | 26 => (24, 40)
  | 28 => (26, 42)
  | 29 => (28, 42)
  | _ => (0,0)
private theorem checked15 : ∀ j : Fin 30, 15≤j.val → Nat.Coprime 15 j.val → Valid 15 j.val (table15 j.val) := by decide
private theorem bound15 {b : ℕ} (hle : 15≤b) (hab : Nat.Coprime 15 b) : FourGap 15 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 15 b 30 2 60 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked15 ⟨b,by omega⟩ hle hab)
private def table16 : ℕ → ℕ × ℕ
  | 17 => (16, 46)
  | 19 => (16, 44)
  | 21 => (18, 46)
  | 23 => (9, 54)
  | 25 => (20, 46)
  | 27 => (15, 50)
  | 29 => (22, 46)
  | _ => (0,0)
private theorem checked16 : ∀ j : Fin 30, 16≤j.val → Nat.Coprime 16 j.val → Valid 16 j.val (table16 j.val) := by decide
private theorem bound16 {b : ℕ} (hle : 16≤b) (hab : Nat.Coprime 16 b) : FourGap 16 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 16 b 30 24 66 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked16 ⟨b,by omega⟩ hle hab)
private def table17 : ℕ → ℕ × ℕ
  | 18 => (0, 61)
  | 19 => (14, 50)
  | 20 => (14, 49)
  | 21 => (18, 50)
  | 22 => (10, 55)
  | 23 => (16, 50)
  | 24 => (18, 50)
  | 25 => (12, 54)
  | 26 => (18, 50)
  | 27 => (21, 49)
  | 28 => (20, 50)
  | 29 => (22, 50)
  | _ => (0,0)
private theorem checked17 : ∀ j : Fin 30, 17≤j.val → Nat.Coprime 17 j.val → Valid 17 j.val (table17 j.val) := by decide
private theorem bound17 {b : ℕ} (hle : 17≤b) (hab : Nat.Coprime 17 b) : FourGap 17 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 17 b 30 24 72 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked17 ⟨b,by omega⟩ hle hab)
private def table18 : ℕ → ℕ × ℕ
  | 19 => (17, 51)
  | 23 => (22, 48)
  | 25 => (20, 54)
  | 29 => (22, 52)
  | _ => (0,0)
private theorem checked18 : ∀ j : Fin 30, 18≤j.val → Nat.Coprime 18 j.val → Valid 18 j.val (table18 j.val) := by decide
private theorem bound18 {b : ℕ} (hle : 18≤b) (hab : Nat.Coprime 18 b) : FourGap 18 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 18 b 30 2 84 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked18 ⟨b,by omega⟩ hle hab)
private def table19 : ℕ → ℕ × ℕ
  | 20 => (0, 73)
  | 21 => (16, 56)
  | 22 => (20, 52)
  | 23 => (5, 65)
  | 24 => (20, 55)
  | 25 => (20, 54)
  | 26 => (24, 54)
  | 27 => (22, 54)
  | 28 => (26, 52)
  | 29 => (28, 52)
  | _ => (0,0)
private theorem checked19 : ∀ j : Fin 30, 19≤j.val → Nat.Coprime 19 j.val → Valid 19 j.val (table19 j.val) := by decide
private theorem bound19 {b : ℕ} (hle : 19≤b) (hab : Nat.Coprime 19 b) : FourGap 19 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 19 b 30 2 82 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked19 ⟨b,by omega⟩ hle hab)
private def table20 : ℕ → ℕ × ℕ
  | 21 => (18, 56)
  | 23 => (5, 70)
  | 27 => (18, 60)
  | 29 => (5, 70)
  | _ => (0,0)
private theorem checked20 : ∀ j : Fin 30, 20≤j.val → Nat.Coprime 20 j.val → Valid 20 j.val (table20 j.val) := by decide
private theorem bound20 {b : ℕ} (hle : 20≤b) (hab : Nat.Coprime 20 b) : FourGap 20 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 20 b 30 2 80 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked20 ⟨b,by omega⟩ hle hab)
private def table21 : ℕ → ℕ × ℕ
  | 22 => (20, 60)
  | 23 => (12, 66)
  | 25 => (20, 60)
  | 26 => (18, 63)
  | 29 => (5, 75)
  | _ => (0,0)
private theorem checked21 : ∀ j : Fin 30, 21≤j.val → Nat.Coprime 21 j.val → Valid 21 j.val (table21 j.val) := by decide
private theorem bound21 {b : ℕ} (hle : 21≤b) (hab : Nat.Coprime 21 b) : FourGap 21 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 21 b 30 24 96 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked21 ⟨b,by omega⟩ hle hab)
private def table22 : ℕ → ℕ × ℕ
  | 23 => (22, 62)
  | 25 => (20, 64)
  | 27 => (22, 64)
  | 29 => (28, 60)
  | _ => (0,0)
private theorem checked22 : ∀ j : Fin 30, 22≤j.val → Nat.Coprime 22 j.val → Valid 22 j.val (table22 j.val) := by decide
private theorem bound22 {b : ℕ} (hle : 22≤b) (hab : Nat.Coprime 22 b) : FourGap 22 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 22 b 30 2 106 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked22 ⟨b,by omega⟩ hle hab)
private def table23 : ℕ → ℕ × ℕ
  | 24 => (10, 75)
  | 25 => (20, 68)
  | 26 => (0, 85)
  | 27 => (24, 68)
  | 28 => (22, 68)
  | 29 => (22, 68)
  | _ => (0,0)
private theorem checked23 : ∀ j : Fin 30, 23≤j.val → Nat.Coprime 23 j.val → Valid 23 j.val (table23 j.val) := by decide
private theorem bound23 {b : ℕ} (hle : 23≤b) (hab : Nat.Coprime 23 b) : FourGap 23 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 23 b 30 2 104 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked23 ⟨b,by omega⟩ hle hab)
private def table24 : ℕ → ℕ × ℕ
  | 25 => (24, 66)
  | 29 => (6, 84)
  | _ => (0,0)
private theorem checked24 : ∀ j : Fin 30, 24≤j.val → Nat.Coprime 24 j.val → Valid 24 j.val (table24 j.val) := by decide
private theorem bound24 {b : ℕ} (hle : 24≤b) (hab : Nat.Coprime 24 b) : FourGap 24 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 24 b 30 2 102 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked24 ⟨b,by omega⟩ hle hab)
private def table25 : ℕ → ℕ × ℕ
  | 26 => (18, 75)
  | 27 => (22, 74)
  | 28 => (26, 70)
  | 29 => (28, 70)
  | _ => (0,0)
private theorem checked25 : ∀ j : Fin 30, 25≤j.val → Nat.Coprime 25 j.val → Valid 25 j.val (table25 j.val) := by decide
private theorem bound25 {b : ℕ} (hle : 25≤b) (hab : Nat.Coprime 25 b) : FourGap 25 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 25 b 30 2 100 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked25 ⟨b,by omega⟩ hle hab)
private def table26 : ℕ → ℕ × ℕ
  | 27 => (24, 74)
  | 29 => (22, 77)
  | _ => (0,0)
private theorem checked26 : ∀ j : Fin 30, 26≤j.val → Nat.Coprime 26 j.val → Valid 26 j.val (table26 j.val) := by decide
private theorem bound26 {b : ℕ} (hle : 26≤b) (hab : Nat.Coprime 26 b) : FourGap 26 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 26 b 30 2 128 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked26 ⟨b,by omega⟩ hle hab)
private def table27 : ℕ → ℕ × ℕ
  | 28 => (0, 103)
  | 29 => (24, 80)
  | _ => (0,0)
private theorem checked27 : ∀ j : Fin 30, 27≤j.val → Nat.Coprime 27 j.val → Valid 27 j.val (table27 j.val) := by decide
private theorem bound27 {b : ℕ} (hle : 27≤b) (hab : Nat.Coprime 27 b) : FourGap 27 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 27 b 30 2 126 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked27 ⟨b,by omega⟩ hle hab)
private def table28 : ℕ → ℕ × ℕ
  | 29 => (28, 82)
  | _ => (0,0)
private theorem checked28 : ∀ j : Fin 30, 28≤j.val → Nat.Coprime 28 j.val → Valid 28 j.val (table28 j.val) := by decide
private theorem bound28 {b : ℕ} (hle : 28≤b) (hab : Nat.Coprime 28 b) : FourGap 28 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 28 b 30 2 124 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked28 ⟨b,by omega⟩ hle hab)
private def table29 : ℕ → ℕ × ℕ
  | _ => (0,0)
private theorem checked29 : ∀ j : Fin 30, 29≤j.val → Nat.Coprime 29 j.val → Valid 29 j.val (table29 j.val) := by decide
private theorem bound29 {b : ℕ} (hle : 29≤b) (hab : Nat.Coprime 29 b) : FourGap 29 b := by
  by_cases hb : 30 ≤ b
  · exact four_of_certificate 29 b 30 2 122 hab (by decide) (by omega) (by decide) hb (by decide) (by decide) (by decide)
  · exact four_of_small (by decide) hab (checked29 ⟨b,by omega⟩ hle hab)
private theorem ordered {a b : ℕ} (ha : 2≤a) (hle : a≤b) (hab : a.Coprime b) : FourGap a b := by
  by_cases h : 30≤a
  · exact four_large h (by omega) hab
  · have h' : a≤29 := by omega
    interval_cases a
    · exact four_two hle hab
    · exact bound3 hle hab
    · exact bound4 hle hab
    · exact bound5 hle hab
    · exact bound6 hle hab
    · exact bound7 hle hab
    · exact bound8 hle hab
    · exact bound9 hle hab
    · exact bound10 hle hab
    · exact bound11 hle hab
    · exact bound12 hle hab
    · exact bound13 hle hab
    · exact bound14 hle hab
    · exact bound15 hle hab
    · exact bound16 hle hab
    · exact bound17 hle hab
    · exact bound18 hle hab
    · exact bound19 hle hab
    · exact bound20 hle hab
    · exact bound21 hle hab
    · exact bound22 hle hab
    · exact bound23 hle hab
    · exact bound24 hle hab
    · exact bound25 hle hab
    · exact bound26 hle hab
    · exact bound27 hle hab
    · exact bound28 hle hab
    · exact bound29 hle hab
theorem factor_four_gap (a b : ℕ) (ha : 2≤a) (hb : 2≤b) (hab : a.Coprime b) : FourGap a b := by
  rcases le_total a b with h|h
  · exact ordered ha h hab
  · obtain ⟨n,hn,hg⟩ := ordered hb h hab.symm
    refine ⟨n, ?_, ?_⟩
    · simpa [Nat.sub_sub, Nat.add_comm, Nat.mul_comm] using hn
    · rintro ⟨x,y,he,hc⟩
      exact hg ⟨y,x,by simpa [add_comm] using he,hc.symm⟩

def GreatestGap (a b g : ℕ) : Prop := IsGreatest {n : ℕ | ¬ PrimitiveRep a b n} g

theorem conjecture72 (a b g : ℕ) (ha : 2≤a) (hb : 2≤b) (hab : a.Coprime b)
    (hg : GreatestGap a b g) : 4*(a*b-a-b) ≤ g := by
  obtain ⟨n,hn,h⟩ := factor_four_gap a b ha hb hab
  exact hn.trans (hg.2 h)

theorem uniform_lower_bound (L a b g : ℕ) (ha : (L+2).factorial ≤ a)
    (hb : (L+2).factorial ≤ b) (hab : a.Coprime b) (hg : GreatestGap a b g) :
    L*a*b ≤ g := by
  obtain ⟨n,hn,h⟩ := uniform_gap L a b ha hb hab
  exact hn.trans (hg.2 h)

theorem counterexample_gaps :
    ¬ PrimitiveRep 770 3 13090 ∧ ¬ PrimitiveRep 770 9 82110 ∧
    ¬ PrimitiveRep 1120 3 20570 ∧ ¬ PrimitiveRep 1120 9 129030 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact gap_of_check (u:=2) (v:=3850) (by decide : Nat.Coprime 770 3) (by decide) (by decide) (by decide)
  · exact gap_of_check (u:=6) (v:=8610) (by decide : Nat.Coprime 770 9) (by decide) (by decide) (by decide)
  · exact gap_of_check (u:=2) (v:=6110) (by decide : Nat.Coprime 1120 3) (by decide) (by decide) (by decide)
  · exact gap_of_check (u:=6) (v:=13590) (by decide : Nat.Coprime 1120 9) (by decide) (by decide) (by decide)
theorem successor_examples :
    IsLeast {k : ℕ | 3 < k ∧ k.Coprime 770} 9 ∧
    IsLeast {k : ℕ | 3 < k ∧ k.Coprime 1120} 9 := by
  constructor <;> refine ⟨by decide, ?_⟩ <;> intro k hk <;> by_contra! h
  all_goals
    obtain ⟨hk, hc⟩ := hk
    interval_cases k <;> revert hc <;> decide

#print axioms factorial_grid
#print axioms conjecture72
#print axioms uniform_lower_bound
#print axioms counterexample_gaps
#print axioms successor_examples
end Jaffe
