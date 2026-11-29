import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.Real.Irrational
import Mathlib.Tactic

/-! Records for the distance of sqrt(2) + sqrt(n) to the integers (OEIS A309815). -/
namespace SqrtTwoRecords
noncomputable abbrev alpha := Real.sqrt 2

theorem alpha_sq : alpha^2 = 2 := Real.sq_sqrt (by norm_num)
theorem alpha_bounds : (7/5 : ℝ) < alpha ∧ alpha < 3/2 := by
  have h := alpha_sq
  have hp : 0 ≤ alpha := Real.sqrt_nonneg _
  constructor <;> nlinarith

def IsRecord (n : ℕ) (b : ℤ) : Prop :=
  0 < n ∧ |alpha + Real.sqrt n - b| < 1/2 ∧
  ∀ k : ℕ, 0 < k → k < n → ∀ c : ℤ,
    |alpha + Real.sqrt n - b| < |alpha + Real.sqrt k - c|

/-- Two Pell approximants of comparable sizes have the same slope. -/
theorem pell_separation (p q h j : ℤ)
    (N : |p^2-2*q^2|=1) (N' : |h^2-2*j^2|=1)
    (Q : 0 < q) (J₁ : q < 2*j) (J₂ : j ≤ 2*q)
    (Plo : 7*(q:ℝ)/5 ≤ p) (Phi : (p:ℝ) ≤ 3*q/2)
    (Hlo : 4*(j:ℝ)/3 ≤ h) (Hhi : (h:ℝ) ≤ 3*j/2) :
    h*q=p*j := by
  let T := (p:ℝ)+alpha*q
  let S := (h:ℝ)+alpha*j
  have A := alpha_bounds
  have Qr : 0 < (q:ℝ) := by exact_mod_cast Q
  have J₁r : (q:ℝ) < 2*j := by exact_mod_cast J₁
  have J₂r : (j:ℝ) ≤ 2*q := by exact_mod_cast J₂
  have Jr : 0 < (j:ℝ) := by linarith
  have hTlo : 14*(q:ℝ)/5 < T := by dsimp [T]; nlinarith [mul_pos (sub_pos.mpr A.1) Qr]
  have hThi : T < 3*q := by dsimp [T]; nlinarith [mul_pos (sub_pos.mpr A.2) Qr]
  have hSlo : 41*(j:ℝ)/15 < S := by dsimp [S]; nlinarith [mul_pos (sub_pos.mpr A.1) Jr]
  have hShi : S < 3*j := by dsimp [S]; nlinarith [mul_pos (sub_pos.mpr A.2) Jr]
  have Tpos : 0 < T := by linarith
  have Spos : 0 < S := by linarith
  have lo : 4*T/9 < S := by linarith
  have hi : S < 9*T/4 := by linarith
  have key : S^2+T^2 < 2*alpha*S*T := by
    nlinarith only [mul_pos (sub_pos.mpr lo) (sub_pos.mpr hi),
      mul_pos (mul_pos (sub_pos.mpr A.1) Spos) Tpos, mul_pos Spos Tpos]
  let U := (p:ℝ)^2-2*q^2
  let V := (h:ℝ)^2-2*j^2
  have hU : |U|=1 := by dsimp [U]; exact_mod_cast N
  have hV : |V|=1 := by dsimp [V]; exact_mod_cast N'
  have ident : 2*alpha*S*T*((h:ℝ)*q-p*j)=V*T^2-U*S^2 := by
    dsimp [S,T,U,V]
    linear_combination ((h:ℝ)*q-j*p)*(2*alpha*j*q+h*q+j*p) * alpha_sq
  have hbound : |2*alpha*S*T*((h:ℝ)*q-p*j)| ≤ S^2+T^2 := by
    rw [ident]
    calc |V*T^2-U*S^2| ≤ |V*T^2|+|U*S^2| := abs_sub _ _
         _ = _ := by rw [abs_mul,abs_mul,hU,hV,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]; ring
  have positive : 0 < 2*alpha*S*T := by have hp := A.1; positivity
  rw [abs_mul,abs_of_pos positive] at hbound
  have small : |(h:ℝ)*q-p*j| < 1 := by
    have L := hbound.trans_lt key
    apply (mul_lt_mul_iff_right₀ positive).mp
    simpa only [mul_one] using L
  have Z : |h*q-p*j| < 1 := by exact_mod_cast small
  have := abs_lt.mp Z
  omega

theorem classify_approximation (p q h j : ℤ)
    (N : |p^2-2*q^2|=1) (hq : 5 ≤ q)
    (Plo : 7*(q:ℝ)/5 ≤ p) (Phi : (p:ℝ) ≤ 3*q/2)
    (hj : 0 < j) (J₂ : j ≤ 2*q)
    (parity : j ≤ q ∨ (Odd h ∧ Even j))
    (close : |(h:ℝ)/(j:ℝ)-alpha| ≤ 1/(2*(q:ℝ)^2)) :
    h*q=p*j := by
  have Q : (5:ℝ) ≤ q := by exact_mod_cast hq
  have Qpos : (0:ℝ) < q := by linarith
  have J : (0:ℝ) < j := by exact_mod_cast hj
  have J₂r : (j:ℝ) ≤ 2*q := by exact_mod_cast J₂
  let u := (h:ℝ)/(j:ℝ)
  have hu : u*j=h := by dsimp [u]; field_simp
  change |u-alpha| ≤ _ at close
  have h50 : 1/(2*(q:ℝ)^2) ≤ 1/50 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [sq_nonneg ((q:ℝ)-5)]
  have e := abs_le.1 (close.trans h50)
  have αhi : alpha < 29/20 := by nlinarith [alpha_sq,Real.sqrt_nonneg (2:ℝ)]
  have uL : 4/3 ≤ u := by linarith [alpha_bounds.1,e.1]
  have uU : u ≤ 3/2 := by linarith [e.2]
  have hL : 4*(j:ℝ)/3 ≤ h := by nlinarith [mul_le_mul_of_nonneg_right uL J.le]
  have hU : (h:ℝ) ≤ 3*j/2 := by nlinarith [mul_le_mul_of_nonneg_right uU J.le]
  have hmult : |u-alpha| *(2*(q:ℝ)^2) ≤ 1 := (le_div_iff₀ (by positivity)).1 close
  have gain : |u-alpha| *(u+alpha)*(2*(q:ℝ)^2) < 3 := by
    have huP : 0 ≤ u+alpha := by linarith [alpha_bounds.1]
    nlinarith only [mul_le_mul_of_nonneg_right hmult huP, uU, alpha_bounds.2]
  let norm := h^2-2*j^2
  have rewriteNorm : |(norm:ℝ)|=|u-alpha| *(u+alpha)*j^2 := by
    have eq' : (norm:ℝ)=(u-alpha)*(u+alpha)*j^2 := by
      dsimp [norm]; push_cast
      rw [←hu]
      linear_combination (j:ℝ)^2 * alpha_sq
    rw [eq',abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (j:ℝ)),
      abs_of_nonneg (show 0 ≤ u+alpha by linarith [alpha_bounds.1])]
  have hbound : |(norm:ℝ)| *(2*(q:ℝ)^2) < 3*j^2 := by
    rw [rewriteNorm]
    nlinarith only [mul_lt_mul_of_pos_right gain (sq_pos_of_pos J)]
  have N6 : |norm|<6 := by
    have Hj : (j:ℝ)^2 ≤ (2*q)^2 := by gcongr
    have h' : |(norm:ℝ)| < 6 := by
      by_contra! hv
      nlinarith only [hbound,Hj,mul_le_mul_of_nonneg_right hv (sq_nonneg (q:ℝ))]
    exact_mod_cast h'
  have nz : norm ≠ 0 := by
    intro z
    have z' : (norm:ℝ)=0 := by exact_mod_cast z
    have zu : u=alpha := by
      rw [← abs_eq_zero] at z'
      rw [rewriteNorm] at z'
      rcases mul_eq_zero.mp z' with h|h
      · rcases mul_eq_zero.mp h with a|a
        · exact sub_eq_zero.mp (abs_eq_zero.mp a)
        · linarith [alpha_bounds.1]
      · nlinarith
    have irr := irrational_sqrt_two
    exact irr ⟨(h:ℚ)/j, by push_cast; exact zu⟩
  have N1 : |norm|=1 := by
    rcases parity with jle|⟨⟨v,hv⟩, ⟨w,hw⟩⟩
    · have jle' : (j:ℝ) ≤ q := by exact_mod_cast jle
      have hj2 : (j:ℝ)^2 ≤ (q:ℝ)^2 := by gcongr
      have h' : |(norm:ℝ)| < 2 := by
        by_contra! hh
        nlinarith only [hbound,hj2,mul_le_mul_of_nonneg_right hh (sq_nonneg (q:ℝ)),sq_pos_of_pos Qpos]
      have h'' : |norm| < 2 := by exact_mod_cast h'
      have hnpos := abs_pos.mpr nz
      omega
    · have evenV : Even (v*(v+1)) := by
        rcases Int.even_or_odd v with ⟨k,hk⟩|⟨k,hk⟩
        · exact ⟨k*(v+1),by rw [hk];ring⟩
        · exact ⟨v*(k+1),by rw [hk];ring⟩
      obtain ⟨k,hk⟩ := evenV
      have eqN : norm=8*(k-w^2)+1 := by
        dsimp [norm]
        rw [hv,hw]; nlinarith only [hk]
      have bounds := abs_lt.mp N6
      have : norm = 1 := by omega
      rw [this,abs_one]
  have J₁ : q < 2*j := by
    have Nreal : |(norm:ℝ)|=1 := by exact_mod_cast N1
    rw [Nreal,one_mul] at hbound
    by_contra! hn
    have hn' : (2:ℝ)*j ≤ q := by exact_mod_cast hn
    have hn2 : ((2:ℝ)*j)^2 ≤ (q:ℝ)^2 := by gcongr
    nlinarith only [hn2,hbound,sq_pos_of_pos J]
  exact pell_separation p q h j N N1 (by omega) J₁ J₂ Plo Phi hL hU

theorem candidate (p q : ℤ) (N : |p^2-2*q^2|=1)
    (Plo : 7*(q:ℝ)/5 ≤ p) (Phi : (p:ℝ) ≤ 3*q/2)
    (size : (p=7 ∧ q=5) ∨ 12 ≤ q) :
    ∃ x : ℕ, 0 < x ∧ |alpha + Real.sqrt x - q| ≤ 1/(2*(q:ℝ)^2) := by
  rcases size with ⟨rfl,rfl⟩|Q
  · refine ⟨13,by decide,?_⟩
    push_cast
    have A := alpha_sq
    have H := Real.sq_sqrt (x := (13:ℝ)) (by norm_num)
    have hp := Real.sqrt_nonneg (13:ℝ)
    have hα := Real.sqrt_nonneg (2:ℝ)
    have a1 : 14/10 ≤ alpha := by nlinarith
    have a2 : alpha ≤ 14143/10000 := by nlinarith
    have b1 : 36/10 ≤ Real.sqrt 13 := by nlinarith
    have b2 : Real.sqrt 13 ≤ 36056/10000 := by nlinarith
    rw [abs_le]; constructor <;> linarith
  · let X := q^2+2-2*p
    have Qr : (12:ℝ) ≤ q := by exact_mod_cast Q
    have Qp : 0 < (q:ℝ) := by linarith
    have hX : 0 < X := by
      change 0 < q^2+2-2*p
      exact_mod_cast (show 0 < (q:ℝ)^2+2-2*p by nlinarith [mul_pos Qp (show 0 < (q:ℝ)-3 by linarith)])
    refine ⟨X.toNat,by omega,?_⟩
    have castX : (X.toNat:ℝ)=(q:ℝ)^2+2-2*p := by
      rw [show (X.toNat:ℝ)=((X.toNat:ℤ):ℝ) by norm_cast,Int.toNat_of_nonneg hX.le]
      dsimp [X]; push_cast; ring
    let b := Real.sqrt (X.toNat:ℝ)
    have b2 : b^2=(q:ℝ)^2+2-2*p := by rw [← castX]; exact Real.sq_sqrt (by positivity)
    have bp : 0 ≤ b := Real.sqrt_nonneg _
    have bl : (q:ℝ)-2 ≤ b := by
      apply (sq_le_sq₀ (by linarith) bp).1
      nlinarith only [b2,Phi,Qr]
    let H := b+q-alpha
    let T := (p:ℝ)+alpha*q
    have hlo : 2*(q:ℝ)-4 < H := by dsimp [H]; linarith [alpha_bounds.2]
    have hpos : 0 < H := by linarith
    have tlo : 14*(q:ℝ)/5 < T := by
      dsimp [T]; nlinarith only [Plo,mul_pos (sub_pos.mpr alpha_bounds.1) Qp]
    have tpos : 0 < T := by linarith
    have prod : 4*(q:ℝ)^2 ≤ H*T := by
      have hh : 0 ≤ 2*(q:ℝ)-4 := by linarith
      have k := mul_le_mul hlo.le tlo.le (by positivity : 0 ≤ 14*(q:ℝ)/5) hpos.le
      nlinarith only [k,mul_nonneg Qp.le (show 0 ≤ (q:ℝ)-12 by linarith)]
    have delta : (alpha+b-q)*H = 2*(alpha*q-p) := by
      dsimp [H]; nlinarith only [b2,alpha_sq]
    have pell : |(alpha*q-p)*T|=1 := by
      have D : (alpha*q-p)*T = -((p:ℝ)^2-2*(q:ℝ)^2) := by
        dsimp [T]; linear_combination (q:ℝ)^2 * alpha_sq
      rw [D,abs_neg]; exact_mod_cast N
    rw [abs_mul,abs_of_pos tpos] at pell
    have delta' := congrArg abs delta
    rw [abs_mul,abs_of_pos hpos,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)] at delta'
    have final : |alpha+b-q| * (H*T) = 2 := by
      rw [←mul_assoc,delta',mul_assoc,pell,mul_one]
    change |alpha+b-q| ≤ _
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [final,mul_le_mul_of_nonneg_left prod (abs_nonneg (alpha+b-q))]

theorem first_hit (p q : ℤ) (N : |p^2-2*q^2|=1)
    (Plo : 7*(q:ℝ)/5 ≤ p) (Phi : (p:ℝ) ≤ 3*q/2)
    (size : (p=7 ∧ q=5) ∨ 12 ≤ q) :
    ∃ n : ℕ, ∃ b : ℤ, IsRecord n b ∧ (b^2+2-(n:ℤ))*q = 2*b*p := by
  classical
  have hq : 5 ≤ q := by rcases size with ⟨_,rfl⟩|h <;> omega
  have Q : (5:ℝ) ≤ q := by exact_mod_cast hq
  let E := 1/(2*(q:ℝ)^2)
  have Epos : 0 < E := by dsimp [E]; positivity
  have E50 : E ≤ 1/50 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [sq_nonneg ((q:ℝ)-5)]
  obtain ⟨X,hX,hXq⟩ := candidate p q N Plo Phi size
  let hit := fun n : ℕ => 0 < n ∧ ∃ b : ℤ, |alpha+Real.sqrt n-b| ≤ E
  have hhit : ∃ n, hit n := ⟨X,hX,q,hXq⟩
  let n := Nat.find hhit
  obtain ⟨hn,b,hb⟩ := (Nat.find_spec hhit : hit n)
  have hle : n ≤ X := Nat.find_min' hhit (show hit X from ⟨hX,q,hXq⟩)
  refine ⟨n,b,⟨hn,by linarith,?_⟩,?_⟩
  · intro k hk hkn c
    have hno : ¬ hit k := Nat.find_min hhit hkn
    have hfar : E < |alpha+Real.sqrt k-c| := by
      by_contra! h
      exact hno ⟨hk,c,h⟩
    exact hb.trans_lt hfar
  · have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have u1 : 1 ≤ Real.sqrt (n:ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    have bnd := abs_le.1 hb
    have b₂ : (2:ℤ) ≤ b := by
      have bh : (1:ℝ) < b := by linarith [alpha_bounds.1,bnd.2]
      have bhZ : (1:ℤ) < b := by exact_mod_cast bh
      omega
    have bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have b₂r : (2:ℝ) ≤ b := by exact_mod_cast b₂
    have bq : b ≤ q := by
      have rle := Real.sqrt_le_sqrt (show (n:ℝ) ≤ X by exact_mod_cast hle)
      have h₁ := (abs_le.1 hXq).2
      change alpha+Real.sqrt (X:ℝ)-q ≤ E at h₁
      have hh : (b:ℝ)<(q:ℝ)+1 := by linarith [bnd.1]
      have hh' : b < q+1 := by exact_mod_cast hh
      omega
    let h : ℤ := b^2+2-(n:ℤ)
    let r := Real.sqrt (n:ℝ)
    let f := (r+b-alpha)/(2*b)
    have rootSq : r^2=(n:ℝ) := Real.sq_sqrt (by positivity)
    have f0 : 0 ≤ f := by
      dsimp [f,r]; apply div_nonneg _ (by positivity)
      linarith [alpha_bounds.2]
    have f1 : f ≤ 1 := by
      dsimp [f,r]; apply (div_le_iff₀ (by positivity)).2
      linarith [bnd.2,alpha_bounds.1]
    have eqH : (h:ℝ)/(2*b)-alpha = -(alpha+r-b)*f := by
      dsimp [h,f]; push_cast
      field_simp
      nlinarith only [alpha_sq,rootSq]
    have ch : |(h:ℝ)/(2*b)-alpha| ≤ E := by
      rw [eqH,abs_mul,abs_neg,abs_of_nonneg f0]
      exact (mul_le_mul_of_nonneg_left f1 (abs_nonneg _)).trans (by simpa [r] using hb)
    rcases Int.even_or_odd h with ⟨d,hd⟩|ho
    · have cd : |(d:ℝ)/b-alpha| ≤ E := by
        have hc : (h:ℝ) = d+d := by exact_mod_cast hd
        rwa [hc,show ((d:ℝ)+d)/(2*b)=(d:ℝ)/b by ring] at ch
      have H := classify_approximation p q d b N hq Plo Phi (by omega) (by omega) (.inl bq) cd
      change h*q=2*b*p
      rw [hd]; linear_combination 2*H
    · have H := classify_approximation p q h (2*b) N hq Plo Phi (by omega) (by omega)
        (.inr ⟨ho,⟨b,by ring⟩⟩) (by simpa [E] using ch)
      change h*q=2*b*p
      linear_combination H

open GenContFract

def pellPair : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | k+1 => let (p,q) := pellPair k; (p+2*q,p+q)

private theorem floor_alpha : ⌊alpha⌋ = 1 := by
  apply Int.floor_eq_iff.mpr
  constructor <;> norm_num <;> linarith [alpha_bounds.1,alpha_bounds.2]

private theorem partials (k : ℕ) : (GenContFract.of alpha).s.get? k = some ⟨1,2⟩ := by
  have h1 : ⌊alpha + 1⌋ = 2 := by
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num <;> linarith [alpha_bounds.1,alpha_bounds.2]
  have hn : alpha-1 ≠ 0 := by linarith [alpha_bounds.1]
  have hinv : (alpha-1)⁻¹ = alpha+1 := by
    field_simp [hn]
    nlinarith [alpha_sq]
  have hfirst : IntFractPair.of alpha = ⟨1,alpha-1⟩ := by
    simp [IntFractPair.of,Int.fract,floor_alpha]
  have htail : IntFractPair.of (alpha-1)⁻¹ = ⟨2,alpha-1⟩ := by
    rw [hinv]
    simp only [IntFractPair.of,Int.fract,h1,Int.cast_ofNat]
    congr 1 <;> ring
  have stream (i : ℕ) : IntFractPair.stream alpha i =
      some ⟨if i=0 then 1 else 2,alpha-1⟩ := by
    induction i with
    | zero => simp [IntFractPair.stream_zero,hfirst]
    | succ i ih =>
      rw [IntFractPair.stream_succ_of_some ih hn,htail]
      simp
  have h := get?_of_eq_some_of_succ_get?_intFractPair_stream (stream (k+1))
  simpa using h

/-- The integer pair at index k is exactly the usual pair of continued-fraction
continuants, with the zeroth convergent equal to 1. -/
theorem convergent_pair (k : ℕ) : (GenContFract.of alpha).conts k =
    ⟨((pellPair k).1 : ℝ), ((pellPair k).2 : ℝ)⟩ := by
  induction k using Nat.twoStepInduction with
  | zero => simp [zeroth_cont_eq_h_one, of_h_eq_floor, floor_alpha, pellPair]
  | one => norm_num [first_cont_eq (partials 0),of_h_eq_floor,floor_alpha,pellPair]
  | more k hk hk1 =>
    rw [conts_recurrence (partials (k+1)) hk hk1]
    cases h : pellPair k with
    | mk p q =>
      simp [pellPair,h]
      constructor <;> ring

theorem convergent_value (k : ℕ) : (GenContFract.of alpha).convs k =
    ((pellPair k).1 : ℝ)/((pellPair k).2 : ℝ) := by
  rw [conv_eq_num_div_den,num_eq_conts_a,den_eq_conts_b,convergent_pair]

private theorem pellNorm (k : ℕ) :
    |(pellPair k).1^2-2*(pellPair k).2^2|=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases e : pellPair k with
    | mk p q =>
      rw [e] at ih
      simp only [pellPair,e]
      rw [show (p+2*q)^2-2*(p+q)^2 = -(p^2-2*q^2) by ring,abs_neg]
      exact ih

private theorem sizes (k : ℕ) :
    0 < (pellPair k).2 ∧ (pellPair k).2 ≤ (pellPair k).1 ∧
    2*(pellPair k).1 ≤ 3*(pellPair k).2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases e : pellPair k with
    | mk p q =>
      rw [e] at ih
      simp only [pellPair,e]
      obtain ⟨_,_,_⟩ := ih
      exact ⟨by omega,by omega,by omega⟩

private lemma q_mono : Monotone (fun k => (pellPair k).2) := by
  apply monotone_nat_of_le_succ
  intro k
  have h := sizes k
  cases e : pellPair k with
  | mk p q =>
    rw [e] at h
    change q ≤ (pellPair (k+1)).2
    simp only [pellPair,e]
    obtain ⟨_,_,_⟩ := h
    omega

theorem convergent_data (i : ℕ) :
    ∃ p q : ℤ, (GenContFract.of alpha).convs (i+1) = (p:ℝ)/q ∧
      |p^2-2*q^2|=1 ∧ 7*(q:ℝ)/5 ≤ p ∧ (p:ℝ) ≤ 3*q/2 ∧
      ((p=3 ∧ q=2) ∨ (p=7 ∧ q=5) ∨ 12 ≤ q) := by
  let p := (pellPair (i+1)).1
  let q := (pellPair (i+1)).2
  refine ⟨p,q,convergent_value (i+1),pellNorm (i+1),?_,?_,?_⟩
  · have h := sizes i
    cases e : pellPair i with
    | mk r s =>
      rw [e] at h
      simp only [p,q,pellPair,e,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
      have hu : 2*(r:ℝ) ≤ 3*s := by exact_mod_cast h.2.2
      linarith
  · have h : 2*(p:ℝ) ≤ 3*q := by exact_mod_cast (sizes (i+1)).2.2
    linarith
  · rcases i with _|i
    · decide
    rcases i with _|i
    · decide
    right; right
    exact (show (12:ℤ) ≤ (pellPair 3).2 by decide).trans (q_mono (by omega))

/-- The first nontrivial convergent, 3/2, occurs at x=2 with nearest integer 3. -/
theorem first_record : IsRecord 2 3 := by
  have ha := alpha_bounds
  have ab : |alpha + Real.sqrt (2:ℕ) - (3:ℤ)| = 3-2*alpha := by
    change |alpha+alpha-3|=_
    rw [abs_of_nonpos (by linarith [ha.2])]
    ring
  refine ⟨by decide,?_,?_⟩
  · rw [ab]
    linarith [ha.1]
  · intro k hk hlt c
    have hk1 : k = 1 := by omega
    subst k
    rw [ab]
    norm_num
    rcases le_or_gt c 2 with h|h
    · have h' : (c:ℝ) ≤ 2 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith [ha.1])]
      linarith [ha.1]
    · have h' : (3:ℝ) ≤ c := by exact_mod_cast (show (3:ℤ) ≤ c by omega)
      rw [abs_of_nonpos (by linarith [ha.2])]
      linarith [ha.1]

/-- The integer in a record is precisely the integer selected by rounding. -/
theorem record_round {n : ℕ} {b : ℤ} (h : IsRecord n b) :
    round (alpha + Real.sqrt n) = b := by
  rw [round_eq, Int.floor_eq_iff]
  obtain ⟨ha,hb⟩ := abs_lt.mp h.2.1
  constructor <;> linarith

theorem record_pos {n : ℕ} {b : ℤ} (h : IsRecord n b) : 0 < b := by
  have ha := abs_lt.mp h.2.1
  have hp : (0:ℝ) < b := by linarith [Real.sqrt_nonneg (n:ℝ),alpha_bounds.1]
  exact_mod_cast hp


/-- The number obtained by rounding sqrt(2)+sqrt(n), then applying Israel's formula. -/
noncomputable def approximation (n : ℕ) : ℝ :=
  let b := (round (alpha+Real.sqrt n) : ℝ)
  (b^2+2-n)/(2*b)

/-- Every positive-index continued-fraction convergent of sqrt(2) arises from a record. -/
theorem conjecture (i : ℕ) :
    ∃ n : ℕ, IsRecord n (round (alpha+Real.sqrt n)) ∧
        approximation n = (GenContFract.of (Real.sqrt 2)).convs (i+1) := by
  obtain ⟨p,q,hcf,hN,hL,hU,hcases⟩ := convergent_data i
  have hrep : ∃ n : ℕ, ∃ b : ℤ, IsRecord n b ∧ (b^2+2-(n:ℤ))*q=2*b*p := by
    rcases hcases with ⟨rfl,rfl⟩ | hs
    · exact ⟨2,3,first_record,by decide⟩
    · exact first_hit p q hN hL hU hs
  obtain ⟨n,b,rec,eqb⟩ := hrep
  have rb := record_round rec
  refine ⟨n,rb ▸ rec,?_⟩
  have qpos : 0 < q := by rcases hcases with ⟨_,rfl⟩|⟨_,rfl⟩|h <;> omega
  have bp := record_pos rec
  unfold approximation
  rw [rb,hcf]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  have eqreal : ((b:ℝ)^2+2-n)*q = 2*b*p := by exact_mod_cast eqb
  linarith only [eqreal]

theorem one_excluded {n : ℕ} {b : ℤ} (h : IsRecord n b) :
    b^2 + 2 - (n:ℤ) ≠ 2*b := by
  intro he
  have hn := h.1
  have eqr : (b:ℝ)^2+2-(n:ℝ)=2*b := by exact_mod_cast he
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  have hbp : 0 < b := record_pos h
  by_cases h1 : n=1
  · subst n
    have hh : b=1 := by
      norm_num at he
      have hz : (b-1)*(b-1)=0 := by linarith only [he]
      rcases mul_eq_zero.mp hz with hz|hz <;> omega
    subst b
    have ha := abs_lt.mp h.2.1
    norm_num at ha
    linarith [alpha_bounds.1]
  · have hs : (b:ℝ)-1 < Real.sqrt n := by
      by_contra! hel
      nlinarith [mul_nonneg (sub_nonneg.mpr hel) (Real.sqrt_nonneg (n:ℝ)),
        mul_nonneg (sub_nonneg.mpr hel) (show 0 ≤ (b:ℝ)-1 by exact_mod_cast (show 0 ≤ b-1 by omega))]
    have older := h.2.2 1 (by decide) (by omega) 2
    norm_num at older
    rw [abs_of_nonneg (by linarith [alpha_bounds.1] : 0 ≤ alpha+1-2)] at older
    have low := le_abs_self (alpha+Real.sqrt n-(b:ℝ))
    linarith


theorem initial_absent {n : ℕ} {b : ℤ} (r : IsRecord n b) : approximation n ≠ 1 := by
  unfold approximation
  rw [record_round r]
  intro bad
  have bpos := record_pos r
  have eq₁ := (div_eq_iff (show (2:ℝ)*b ≠ 0 by positivity)).1 bad
  have eq₂ : (b:ℝ)^2+2-n = 2*b := by linarith only [eq₁]
  exact one_excluded r (by exact_mod_cast eq₂)

#print axioms conjecture
#print axioms initial_absent
end SqrtTwoRecords
