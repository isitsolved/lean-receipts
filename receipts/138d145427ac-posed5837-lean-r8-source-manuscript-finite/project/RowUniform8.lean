import RowShort8
import RankPeriod8Scales
import RationalTail8Window

/-! From the shorter side to a single analytic window. The only
arithmetic estimate needed beyond the pair is the §7 lower bound. -/
noncomputable section
open Polynomial Real Trinomial.PeriodTwelve.RankEight Trinomial.RationalTail
open Trinomial.RankWindow Trinomial.FourierTrace Trinomial.WindowBridge
namespace Trinomial.FiniteApplication
variable {p N k L E r u H : ℕ} {s δ b : ℤ} {A B : ℤ[X]} {U : ℝ}

def Seven (p N r : ℕ) : Prop :=
  (1/(1920*exp 1))*Mlog N/(log (Mlog N))^2 ≤ (p:ℝ)^r

def Late (N : ℕ) : Prop := rankThreshold < (1/(1920*exp 1))^2 * log (Mlog N)

/-- The names c and t are those of §§8–14. The last line is the
strict lower bound already forced by §6. -/
structure Ready (z : TraceWindow) : Prop where
  rank : z.rank
  scale : z.H = ⌈(log (Mlog z.N))^2⌉₊
  big : 100000000 ≤ Mlog z.N
  base : z.U ≤ Mlog z.N^8
  ell : z.ℓ ≤ 3*Mlog z.N
  invEll : z.ℓ⁻¹ ≤ 2
  invC : z.c⁻¹ ≤ Mlog z.N^42
  invL : ((z.L:ℝ)⁻¹) ≤ Mlog z.N / exp (Mlog z.N/20)
  eps : z.ε ≤ Mlog z.N / exp (Mlog z.N/20)
  lower : 1 < z.c*z.t*Mlog z.N^202

lemma inverse_cost (w : UniformWindow p N k L E r (H^6) s B U)
    (f : Selected p s N k A B L E r u) :
    (traceScale N L (log ((p:ℝ)^r)))⁻¹ ≤ Mlog N^42 := by
  let M := Mlog N
  have hm : 100000000 ≤ M := w.hm
  have hm1 : 1 ≤ M := by linarith
  have hl : 0 < (L:ℝ) := by exact_mod_cast w.lpos
  have hE := w.epos
  have hN : (N:ℝ) = L*(E:ℝ) := by exact_mod_cast w.hN
  have ha := w.ratio f
  unfold alpha at ha
  rw [div_mul_eq_mul_div,le_div_iff₀ hl,one_mul] at ha
  have hlog : log ((p:ℝ)^r) ≤ 3*M := w.hl
  unfold traceScale
  rw [inv_div,div_le_iff₀ (by positivity)]
  change _ ≤ M^42*((N:ℝ)+1)
  calc
    _ ≤ 2*(L:ℝ)^2*(3*M) := by gcongr
    _ = (L:ℝ)*L*(6*M) := by ring
    _ ≤ (L:ℝ)*(E*M^40)*(M*M) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left ha hl.le)
        (mul_le_mul_of_nonneg_right (by linarith : 6 ≤ M) (by linarith)) (by positivity) (by positivity)
    _ = M^42*N := by rw [hN];ring
    _ ≤ _ := by gcongr;linarith

lemma window_falloff (w : UniformWindow p N k L E r (H^6) s B U)
    (f : Selected p s N k A B L E r u) :
    (L:ℝ)⁻¹ ≤ Mlog N/exp (Mlog N/20) ∧ Mlog N/U ≤ Mlog N/exp (Mlog N/20) := by
  have hlog := (selected_log_length w.hr w.hm f).1
  have hu := w.upos
  have hm := w.mpos
  have hl : 0 < (L:ℝ) := by exact_mod_cast w.lpos
  have hle : exp (Mlog N/20) ≤ L := (le_log_iff_exp_le hl).mp (by linarith)
  have hue : exp (Mlog N/20) ≤ U := by
    apply (le_log_iff_exp_le hu).mp
    rw [← w.hf,log_pow] at hlog
    norm_num at hlog
    linarith
  rw [← one_div]
  constructor <;> gcongr

theorem ShortRows.ready (hr : (p,s,N,k) ∈ remaining)
    (f : ShortRows p s N k A B L E r u δ b) (h7 : Seven p N r) (ht : Late N) :
    ∃ z : TraceWindow, z.N = N ∧ Ready z := by
  let H := ⌈(log (Mlog N))^2⌉₊
  obtain ⟨hH,_,U,w⟩ := window_of_threshold hr f.toSelected ht (show H = _ from rfl)
  have hs := f.window hr w.hw
  have hQ : (1/(1920*exp 1))*Mlog N/(log (Mlog N))^2 ≤ (((p:ℤ)^r:ℤ):ℝ) := by
    push_cast;exact h7
  have ha := w.ratio f.toSelected
  have hx := log_threshold ht
  have ht' := w.rank ha rfl (by linarith) hQ ht
  have hb := w.size_limit ha rfl (by linarith)
  have hL : 0 < ((L:ℤ):ℝ) := by push_cast; exact_mod_cast w.lpos
  let z : TraceWindow := {
    H := H, p := p, k := k, N := N, s := s, W := B, L := L
    c := traceScale N L (log ((p:ℝ)^r)), ℓ := log ((p:ℝ)^r), t := traceCenter B N
    B := size18 (H^6) (Mlog N) (alpha E L) (log ((p:ℝ)^r)) 20000
    ε := Mlog N/U, U := Mlog N^8
    hH := hH, hr := hr, ha := f.chosen, hw := w.hw, hc := w.scale_pos, hl := w.logpos
    hL := hL
    h15 := fun n => by rw [Int.cast_natCast];exact w.fifteen_poly f.toSelected n
    h16 := by rw [Int.cast_natCast];exact w.sixteen
    h18 := fun _ => w.eighteen
    ht := by unfold traceCenter;positivity
    hu := w.center_le f.toSelected, hb := hb }
  obtain ⟨hil,hep⟩ := window_falloff w f.toSelected
  refine ⟨z,rfl,?_,rfl,w.hm,le_rfl,w.hl,?_,inverse_cost w f.toSelected,?_,hep,f.lower hr w.hm⟩
  · intro _
    refine ⟨(p:ℤ)^r,δ,b,_, -offset B/(L:ℝ),f.coprime,hs.2.1,hs.2.2,?_,ht'⟩
    intro n _ hj
    dsimp only [z]
    rw [Int.cast_natCast]
    exact w.nine hj
  · have hp : p.Prime := hr.1
    have hk : 0 < k := hr.2.2.2.1
    have h1 : 0 < r := Nat.pos_of_mul_pos_left (hk.trans_eq f.splitk)
    have hh := Trinomial.FinalWindow.log_half
      (by exact_mod_cast (hp.two_le.trans (Nat.le_self_pow h1.ne' _)) : (2:ℝ) ≤ (p:ℝ)^r)
    change (log ((p:ℝ)^r))⁻¹ ≤ 2
    rw [inv_le_iff_one_le_mul₀ w.logpos];linarith
  · dsimp only [z];rw [Int.cast_natCast];exact hil

#print axioms ShortRows.ready
end Trinomial.FiniteApplication
