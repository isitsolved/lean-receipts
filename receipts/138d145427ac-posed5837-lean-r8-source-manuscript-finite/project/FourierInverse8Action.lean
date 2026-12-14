import FourierInverse8Coeff
import RankWindowTrace
/-! §9. Evaluate the polynomial on a sequence and pass from Fourier
coefficients to the normalized residual, including negative shifts. -/
noncomputable section
open Real Filter Topology MeasureTheory AddCircle
open scoped ComplexConjugate
namespace Trinomial.LogMultiplier
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

open Residues

def action (l : ℝ) (H : ℕ) (U : ℕ → ℝ) (n : ℕ) : ℝ :=
  (diff 1 H U (n+2) - (2-rad l) * diff 1 H U (n+1) + diff 1 H U n)/(1+rad l)

lemma action_sum (l : ℝ) (H : ℕ) (a : ℤ → ℝ) (n : ℕ) :
    HasSum (fun k => pcoeff l H (k-n) * a k) (action l H (fun i => a i) n) := by
  induction H generalizing n with
  | zero =>
    have hδ (m : ℤ) (c : ℝ) : HasSum (fun k => (if k-(n:ℤ) = m then c else 0)*a k)
        (c*a ((n:ℤ)+m)) := by
      have hh := hasSum_single (f:=fun k => (if k-(n:ℤ)=m then c else 0)*a k)
        ((n:ℤ)+m) (fun k hk => by rw [if_neg (show ¬k-(n:ℤ)=m by omega),zero_mul])
      simpa using hh
    have hs := ((hδ 2 (1+rad l)⁻¹).add (hδ 1 (-(2-rad l)/(1+rad l)))).add
      (hδ 0 (1+rad l)⁻¹)
    have ha : action l 0 (fun i => a i) n = (1+rad l)⁻¹*a (n+2) +
        -(2-rad l)/(1+rad l)*a (n+1) + (1+rad l)⁻¹*a ((n:ℤ)+0) := by
      simp only [action,diff]
      push_cast
      rw [add_zero]
      ring
    rw [ha]
    exact hs.congr_fun fun k => by rw [pcoeff_zero,add_mul,add_mul]
  | succ H ih =>
    have ha : action l (H+1) (fun i => a i) n = action l H (fun i => a i) (n+1) -
        action l H (fun i => a i) n := by
      simp only [action,diff,show n+2+1=n+1+2 by omega]
      ring
    rw [ha]
    apply ((ih (n+1)).sub (ih n)).congr_fun
    intro k
    rw [pcoeff_succ,sub_mul,Nat.cast_succ,sub_add_eq_sub_sub]

lemma shifted (a : ℤ → ℝ) (he : ∀ k, a (-k) = a k) (u : ℤ) :
    convolution a u.natAbs = ∑' k, K (k-u) * a k ∧ a (u.natAbs : ℤ) = a u := by
  have hnat (m : ℕ) : convolution a m = ∑' k, K (k-m) * a k := by
    unfold convolution
    exact tsum_congr fun k => by rw [kernel,K,Int.cast_sub,Int.cast_natCast,abs_sub_comm]
  rw [hnat,Int.natCast_natAbs]
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu];exact ⟨rfl,rfl⟩
  rw [abs_of_nonpos hu,he]
  refine ⟨?_,rfl⟩
  rw [←(Equiv.neg ℤ).tsum_eq (fun k => K (k- -u)*a k)]
  exact tsum_congr fun k => by
    change K (-k- -u)*a (-k) = _
    rw [show -k- -u = -(k-u) by ring,K_neg,he]

lemma h_summable {l : ℝ} {H : ℕ} (hs : Summable (coeff l H)) : Summable (h l H) :=
  (Complex.hasSum_re hs.hasSum).summable

lemma kernel_sum (a : ℤ → ℝ) (ha : Summable a) (u : ℤ) :
    Summable (fun k => K (k-u)*a k) := by
  apply Summable.of_norm_bounded ha.norm
  intro k
  rw [norm_mul,Real.norm_eq_abs (K _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (absK _)

/-- Fourier inversion on an even summable sequence. -/
theorem inversion (l : ℝ) {H : ℕ} (hH : 0 < H) (hs : Summable (coeff l H))
    (a : ℤ → ℝ) (ha : Summable a) (he : ∀ k, a (-k) = a k) (n : ℕ) :
    action l H (fun i => a i) n =
      ∑' j : ℤ, h l H j * RankWindow.normalized (convolution a) (fun i => a i)
        l ((n:ℤ)+j).natAbs := by
  let F := fun (j k : ℤ) => h l H j * (K (k-(n+j)) * a k)
  have hf : Summable (Function.uncurry F) := by
    apply Summable.of_norm_bounded (summable_mul_of_summable_norm (h_summable hs).norm ha.norm).norm
    intro p
    simp only [Function.uncurry,F,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
      (by rw [Real.norm_eq_abs];exact absK _)) (norm_nonneg _)
  have hδ : Summable (fun j : ℤ => h l H j * (l*a (n+j))) := by
    let B := ∑' k, ‖a k‖
    have hB (k : ℤ) : ‖a k‖ ≤ B := ha.norm.le_tsum k (fun _ _ => norm_nonneg _)
    apply Summable.of_norm_bounded ((h_summable hs).norm.mul_right (‖l‖*B))
    intro j
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)) (norm_nonneg _)
  let G := fun k : ℤ => (l * h l H (k-n)) * a k
  have ge : (fun j : ℤ => h l H j * (l*a (n+j))) = (G ∘ (Equiv.addLeft (n:ℤ))) := by
    funext j
    simp [G,mul_left_comm,mul_assoc]
  have hg : Summable G := (Equiv.addLeft (n:ℤ)).summable_iff.mp (ge ▸ hδ)
  have hg' : ∑' j : ℤ, h l H j * (l*a (n+j)) = ∑' k, G k := by
    rw [ge];exact (Equiv.addLeft (n:ℤ)).tsum_eq G
  have heF : (fun k => ∑' j, F j k) =
      (fun k => G k + (1+|l|) * (pcoeff l H (k-n) * a k)) := by
    funext k
    simp only [F,G,show ∀ j : ℤ, k-(n+j)=k-n-j from fun j => by ring,←mul_assoc,
      tsum_mul_right,kernel_identity l hH hs]
    ring
  have hid : (fun j : ℤ => h l H j * RankWindow.normalized (convolution a)
      (fun i => a i) l ((n:ℤ)+j).natAbs) =
      (fun j => ((∑' k, F j k) - h l H j * (l*a (n+j))) / (1+|l|)) := by
    funext j
    obtain ⟨hc,hu⟩ := shifted a he (n+j)
    rw [RankWindow.normalized,hc,hu,←mul_div_assoc,mul_sub]
    simp only [F,tsum_mul_left]
  have hp : Summable (fun j => ∑' k, F j k) := hf.prod
  rw [hid,tsum_div_const,hp.tsum_sub hδ,←hf.tsum_comm,hg',heF,
    hg.tsum_add ((action_sum l H a n).summable.mul_left _),tsum_mul_left,
    (action_sum l H a n).tsum_eq,add_sub_cancel_left,mul_div_cancel_left₀ _ (by positivity)]

open Polynomial FiniteApplication
theorem trace_inversion {p N k : ℕ} {s : ℤ} {A : ℤ[X]} (hr : (p,s,N,k) ∈ remaining)
    (ha : Side p s N k A) (L l : ℝ) {H : ℕ} (hH : 0 < H)
    (hs : Summable (coeff l H)) (n : ℕ) :
    action l H (RankWindow.sample A L) n =
      ∑' j : ℤ, h l H j * RankWindow.normalized (RankWindow.fourier A L)
        (RankWindow.sample A L) l ((n:ℤ)+j).natAbs := by
  exact inversion l hH hs (traceData A L) (trace_inputs hr ha L).1 (fun j => by
    simp [traceData,reciprocalTrace]) n

#print axioms inversion
#print axioms trace_inversion
end Trinomial.LogMultiplier
