import C3Extension104
import C3Slope104

/-! Finite jet version of C3. An exact order statement over the original
field, without an algebraic-closure hypothesis or a local uniformizer. -/
namespace Erdos104C3
open Erdos104.OrderDet Polynomial Finset
noncomputable section

variable {K F : Type*} [Field K] [Field F] {u : LocalOrder K} {g : Gauge F}
    {f : K →+* F} {p q r c : ℕ → Point K} {k m : ℕ} {a θ : ℝ}

def project (f : K →+* F) (k : ℕ) (p : ℕ → Point K) : Point F[X] :=
  (trunc k (fun i => f (p i).1),trunc k (fun i => f (p i).2))

abbrev atOrder (f : K →+* F) (k : ℕ) (p : ℕ → Point K) :=
  pairMap (cut F k) (project f k p)

theorem project_zero (f : K →+* F) (hk : 0 < k) (p : ℕ → Point K) :
    pairMap constantCoeff (project f k p) = pairMap f (p 0) := by
  simp only [pairMap,project,constantCoeff_apply,trunc_spec,if_pos hk]

theorem Convolution.ident (h : Convolution k p c) (f : K →+* F) :
    norm2 (atOrder f k p) (atOrder f k c) = 1 := by
  change (cut F k _-cut F k _)*(cut F k _-cut F k _)=1
  rw [←map_sub,←map_sub,←map_mul,←map_one (cut F k),cut_eq]
  intro i hi
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun l r => coeff _ l * coeff _ r)]
  have z := congrArg f (h i hi)
  rw [map_sum,apply_ite f,map_one,map_zero] at z
  rw [Polynomial.coeff_one,←z]
  refine sum_congr rfl ?_
  intro j hj
  have b := mem_range.mp hj
  simp only [project,coeff_sub,trunc_spec,if_pos (by omega : j < k),
    if_pos (by omega : i-j < k),map_mul,map_sub]

structure Inside (u : LocalOrder K) (k : ℕ) (a θ : ℝ) (q : ℕ → Point K) : Prop where
  low : ∀ i < k, u.filter.high (a-θ) (q i).1
  upper : ∀ i < k, u.filter.high (-a-θ) (q i).2

structure Local (u : LocalOrder K) (k : ℕ) (a θ : ℝ)
    (p q r c : ℕ → Point K) : Prop where
  left : Inside u k a θ q
  right : Inside u k a θ r
  contact : u.filter.high (-a+1000*θ) ((q 0).2 - (r 0).2)
  split : ¬u.filter.high (a+θ) ((q 0).1 - (r 0).1)
  live : ¬u.filter.high (-a+θ) ((q 1).2 - (r 1).2)
  l : Convolution k q c
  r : Convolution k r c
  p : Convolution k p c

def source (f : K →+* F) (k : ℕ) (q r c : ℕ → Point K) : Data F[X] :=
  (project f k q,project f k r,project f k c)

theorem projected {x : ℕ → K} (inj : ∀ a x, g.high a (f x) ↔ u.filter.high a x)
    (h : ∀ i < k, u.filter.high a (x i)) : (g.poly 0).high a (trunc k (fun i => f (x i))) := by
  apply Gauge.scale_top.mpr
  intro i
  rw [trunc_spec,mul_zero,sub_zero]
  split
  next h' => exact (inj _ _).mpr (h i h')
  next => exact g.zero _

theorem Local.eligible (h : Local u k a θ p q r c)
    (inj : ∀ a x, g.high a (f x) ↔ u.filter.high a x) (hk : 1 < k) :
    Eligible g a θ (source f k q r c) := by
  have h0 : 0 < k := by omega
  refine ⟨⟨projected inj h.left.low,projected inj h.left.upper,
    projected inj h.right.low,projected inj h.right.upper⟩,?_,?_,?_⟩
  · simp only [source,project,coeff_sub,trunc_spec,if_pos h0,←map_sub,inj,h.contact]
  · simp only [source,project,coeff_sub,trunc_spec,if_pos h0,←map_sub,inj,h.split,not_false_eq_true]
  · simp only [source,project,coeff_sub,trunc_spec,if_pos hk,←map_sub,inj,h.live,not_false_eq_true]

theorem Local.radial (h : Local u k a θ p q r c) (f : K →+* F) :
    radial (atOrder f k p) (dataMap (cut F k) (source f k q r c)) :=
  ⟨h.l.ident f,h.r.ident f,h.p.ident f⟩

theorem source_zero (f : K →+* F) (h : 0 < k) (q r c : ℕ → Point K) :
    dataMap constantCoeff (source f k q r c) = dataMap f (q 0,r 0,c 0) := by
  simp only [source,dataMap,project_zero f h]

variable {q' r' c' q'' r'' c'' : ℕ → Point K}

theorem estimate (cons : constants u) (depth : Large m k) (hk : 1 < k) (pos : 0 < θ)
    (i : Local u k a θ p q r c) (j : Local u k a θ p q' r' c')
    (l : Local u k a θ p q'' r'' c'') :
    u.filter.high (m*(1000*θ)) (raw (q 0,r 0,c 0) (q' 0,r' 0,c' 0) (q'' 0,r'' 0,c'' 0)) := by
  obtain ⟨L,inst,v,φ,cl,sq,inj⟩ := cons.coefficients
  have e := payment depth pos cl sq (i.eligible inj hk) (j.eligible inj hk)
    (l.eligible inj hk) (i.radial φ) (j.radial φ) (l.radial φ)
  rw [source_zero φ depth.1,source_zero φ depth.1,source_zero φ depth.1,←raw_map,inj] at e
  exact e

end
end Erdos104C3
