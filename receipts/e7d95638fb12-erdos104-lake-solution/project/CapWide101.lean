import CapLabels101
import CapFence101

/-!
# Quantitative exclusion of one narrow-pair / two-far family

This is the direct composition of the real-plane geometry, sampled
chamber, role assignment, hereditary splits, and weighted binary descent.
Only the explicit size and width inequalities below are required. All
counts are of actual original finite records.
-/

namespace CapWide101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapFence101
  CapBinary101 CapLabels101

variable {R V I : Type} [Field R]

def cnt (R : Type) [Field R] (n : Nat) : R := slack 1 n

theorem cnt_zero : cnt R 0=0 := rfl

theorem cnt_succ (n : Nat) : cnt R (n+1)=cnt R n+1 := rfl

theorem cnt_add (n m : Nat) : cnt R (n+m) = cnt R n + cnt R m := by
  induction m with
  | zero => rw [Nat.add_zero,cnt_zero]; grind
  | succ m ih => rw [← Nat.add_assoc,cnt_succ,ih,cnt_succ]; grind

theorem cnt_mul (n m : Nat) : cnt R (n*m) = cnt R n * cnt R m := by
  induction m with
  | zero => rw [Nat.mul_zero,cnt_zero]; grind
  | succ m ih => rw [Nat.mul_succ,cnt_add,ih,cnt_succ]; grind

theorem cnt_constants : cnt R 16 = 16 ∧ cnt R 1536 = 1536 := by
  have h₂ : cnt R 2=2 := by rw [cnt_succ,cnt_succ,cnt_zero]; grind
  have h₃ : cnt R 3=3 := by rw [cnt_succ,h₂]; grind
  have h₄ : cnt R 4=4 := by rw [show 4=2*2 by decide,cnt_mul,h₂]; grind
  have h₈ : cnt R 8=8 := by rw [show 8=2*4 by decide,cnt_mul,h₂,h₄]; grind
  have h₁₆ : cnt R 16=16 := by rw [show 16=4*4 by decide,cnt_mul,h₄]; grind
  refine ⟨h₁₆,?_⟩
  rw [show 1536=3*(2*(16*16)) by decide,cnt_mul,cnt_mul,cnt_mul,h₃,h₂,h₁₆]
  grind

theorem mass_const (s : List V) (a : R) : mass s (fun _ => a) = cnt R s.length * a := by
  induction s with
  | nil => rw [mass_nil,List.length_nil,cnt_zero]; grind
  | cons x s ih => rw [mass_cons,List.length_cons,cnt_succ,ih]; grind

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem cnt_nonneg (n : Nat) : 0 ≤ cnt R n := by
  induction n with
  | zero => rw [cnt_zero]; grind
  | succ n ih => rw [cnt_succ]; grind

theorem cnt_pos {n : Nat} (h : 0 < n) : 0 < cnt R n := by
  cases n with
  | zero => omega
  | succ n => rw [cnt_succ]; have := cnt_nonneg (R := R) n; grind

theorem cnt_mono {n m : Nat} (h : n ≤ m) : cnt R n ≤ cnt R m := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cnt_add]
  have := cnt_nonneg (R := R) z
  grind

theorem uniform_exists (h : PositiveRoots R) {n : Nat} (hn : 0 < n) :
    ∃ w : R, 0 < w ∧ cnt R n*(w*w)=1 := by
  have hc := cnt_pos (R := R) hn
  have he : (1/cnt R n)*cnt R n=1 := Field.div_mul_cancel (by grind)
  have hp : 0 < 1/cnt R n := by
    apply Classical.byContradiction
    intro hh
    have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : 1/cnt R n ≤ 0)
      (by grind : 0 ≤ cnt R n)
    grind
  obtain ⟨w,hw,hf⟩ := h _ (by grind : 0 ≤ 1/cnt R n)
  have hw' : 0 < w := by
    apply Classical.byContradiction
    intro hn
    have hz : w=0 := by grind
    rw [hz] at hf
    grind
  exact ⟨w,hw',by rw [hf]; grind⟩

variable {r p γ : R} {n m : Nat} {s : List V} {es : List I}
  {q : I → Quad V} {role : V → Role}

def Fourth (a : R) := (a*a)*(a*a)

private theorem fourth_strict {a b : R} (ha : 0 < a) (h : a < b) :
    Fourth a < Fourth b := by
  have hs := OrderedRing.mul_pos (by grind : 0 < b-a) (by grind : 0 < b+a)
  have ha' := sq_nonneg a
  have hb' := sq_nonneg b
  have h₁ : 0 < b*b-a*a := by grind
  have h₂ := OrderedRing.mul_pos h₁ (by grind : 0 < b*b+a*a)
  unfold Fourth
  grind

private theorem weight_bound {w M T : R} (hT : 0 < T) (hM : 0 < M)
    (hs : 1 ≤ M*Fourth T) (hl : M*Fourth w ≤ 1) : w ≤ T := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_lt_mul_of_pos_left (fourth_strict hT (by grind : T < w)) hM
  grind

def Uniform (V : Type) (w : R) (l : List I) : Box4 I V R :=
  ⟨⟨fun _ => w,fun _ => w⟩,⟨fun _ => w,fun _ => w⟩,l⟩

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem uniform_total (es : List I) (q : I → Quad V) (w : R) :
    (Uniform V w es).F q=cnt R es.length*Fourth w := mass_const es (Fourth w)

/-- A finite bound with no weights left in the inputs. The hypotheses
number of records and vertices are plain inequalities on list lengths. -/
theorem exclusion (hs : Hereditary R s es q role) (hd : s.Nodup)
    (hr : ∀ e ∈ es, (q e).Aligned role) (hl : Linear s es q)
    (hn : PositiveRoots R) (hpos : 0 < r) (hr' : 128*r ≤ 1)
    (hp : p=r*r*r) (hγ : γ=(p*p)*((p*p)*(p*p))) (hN : 1 ≤ slack γ n)
    (hsz : 0 < es.length)
    (hbig : 1 ≤ cnt R es.length * Fourth (threshold r γ n)) :
    cnt R es.length < 128*r*(cnt R s.length*cnt R s.length) := by
  have hv : 0 < s.length := by
    obtain ⟨e,he⟩ := List.exists_mem_of_length_pos hsz
    exact List.length_pos_of_mem (hl.members e he).1
  obtain ⟨w,hw,hnorm⟩ := uniform_exists hn hv
  let x := Uniform V w es
  have ha : UnitWeight s (fun _ => w) := ⟨fun _ => by grind,by rw [mass_const,hnorm]⟩
  have h₁ : CapBinary101.Unit s x.l := ⟨ha,ha⟩
  have h₂ : CapBinary101.Unit s x.r := h₁
  have hF : x.F q=cnt R es.length*Fourth w := uniform_total _ _ _
  have hm : x.F q ≤ 1 := total_le_one hl ha ha ha ha
  have par := parameters hpos hr' (by grind : (1:R) ≤ 1) hp hγ (G := 1+γ) rfl
  have hT := (threshold_bound par n).1
  have hb := weight_bound hT (cnt_pos hsz) hbig (by rw [← hF]; exact hm)
  apply Classical.byContradiction
  intro hno
  have hD : 128*r ≤ x.F q := by
    have he : 128*r*(cnt R s.length*cnt R s.length) ≤ cnt R es.length := by grind
    have hh := OrderedRing.mul_le_mul_of_nonneg_right he (sq_nonneg (w*w))
    have hid : 128*r*(cnt R s.length*cnt R s.length)*((w*w)*(w*w)) =
        128*r*((cnt R s.length*(w*w))*(cnt R s.length*(w*w))) := by grind
    rw [hid,hnorm] at hh
    rw [hF]
    unfold Fourth
    grind
  have hh := CapLabels101.iterate hs hd hr hl hn h₁ h₂ hpos hD hp hγ n
    (fun _ => ⟨hb,hb⟩) (fun _ => ⟨hb,hb⟩)
  grind

private theorem localized_count {L : List V} {marks : List I}
    (hn : 0 < L.length)
    (hc : marks.length*m*m ≤ 1536*L.length*L.length*es.length)
    (hd : 50331648*r*(cnt R L.length*cnt R L.length) ≤ cnt R marks.length) :
    128*r*((16*cnt R m)*(16*cnt R m)) ≤ cnt R es.length := by
  have hh := cnt_mono (R := R) hc
  simp only [cnt_mul,(cnt_constants (R := R)).2] at hh
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hd (sq_nonneg (cnt R m))
  have hp := cnt_pos (R := R) hn
  apply le_mul_cancel (OrderedRing.mul_pos hp hp)
  grind

/-- Quantitative two-near/two-far obstruction. For any requested density
δ use r=δ/50331648, p=r³, γ=p⁶, then n with nγ≥1, then sufficiently
large m, then sufficiently small ε. Neither n,m nor ε depends on the
size of the actual data set. Width H ε²/32 is allowed. -/
theorem wide_bound (L : List V) (marks : List I)
    (hn : PositiveRoots R) (hpos : 0 < r) (hr : 128*r ≤ 1)
    (hp : p=r*r*r) (hγ : γ=(p*p)*((p*p)*(p*p))) (hN : 1 ≤ slack γ n)
    (hm : 16 ≤ m) (hsz : m ≤ L.length)
    (hbig : 1 ≤ 128*r*((16*cnt R m)*(16*cnt R m))*Fourth (threshold r γ n))
    (x y : V → R) (z H ε : R) (w : I → Quad V)
    (hcap : Cap L x y) (hH : 0 < H) (hε : 0 < ε) (he : 2*ε < 1)
    (hwidth : 100^((16*m)*(16*m))*(8*ε) < 1)
    (hw : ∀ e ∈ marks, Wide L x y z H (width H ε) (w e).a (w e).b (w e).c (w e).d)
    (hpair : PairUnique marks w) (hnd : marks.Nodup) (hL : L.Nodup) :
    cnt R marks.length < 50331648*r*(cnt R L.length*cnt R L.length) := by
  apply Classical.byContradiction
  intro hno
  have hc : 50331648*r*(cnt R L.length*cnt R L.length) ≤ cnt R marks.length := by grind
  have hln : 0 < L.length := by omega
  have hmn : 0 < marks.length := by
    have hh := cnt_pos (R := R) hln
    have h₁ := OrderedRing.mul_pos (by grind : 0 < 50331648*r) (OrderedRing.mul_pos hh hh)
    by_cases hm' : marks.length=0
    · rw [hm',cnt_zero] at hc; grind
    · omega
  obtain ⟨U,l,l',q,role,t,_,hU,hu,_,hsel,_,hnd',hpos',hcnt,hpair',hin,hall⟩ :=
    dense_wide_split L marks m hm hsz hmn x y z H ε w hcap hH hε he hwidth hw hpair hnd hL
  have hD := localized_count hln hcnt hc
  have hrole (e : I) (h : e ∈ l') : (q e).Aligned role := hsel.role e h
  have hl := linear_of_aligned hpair' hnd' hin hrole
  have hs : Hereditary R U l' q role :=
    fun u h₁ h₂ h₃ records h₄ h₅ _ h₆ _ => hall u h₁ h₂ h₃ records h₄ h₅ h₆
  have hf : 0 ≤ Fourth (threshold r γ n) := sq_nonneg _
  have hb := OrderedRing.mul_le_mul_of_nonneg_right hD hf
  have hex := exclusion hs hU hrole hl hn hpos hr hp hγ hN hpos'
    (Std.IsPreorder.le_trans _ _ _ hbig hb)
  have hu' := cnt_mono (R := R) hu
  rw [cnt_mul,(cnt_constants (R := R)).1] at hu'
  have h₁ := cnt_nonneg (R := R) U.length
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (mul_le h₁ h₁ hu' hu')
    (by grind : 0 ≤ 128*r)
  grind

/-- The Archimedean property is used only to choose two integer thresholds. -/
def Accumulates (R : Type) [Field R] [LE R] [LT R] : Prop :=
  ∀ a : R, 0 < a → ∃ n : Nat, 1 ≤ slack a n

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem mul_cnt (a : R) (n : Nat) : a*cnt R n=slack a n := by
  induction n with
  | zero => rw [cnt_zero,slack]; grind
  | succ n ih => rw [cnt_succ,slack,← ih]; grind

theorem choose_m (h : Accumulates R) {T : R} (hT : 0 < T) (hr : 0 < r) :
    ∃ m : Nat, 16 ≤ m ∧ 1 ≤ 128*r*((16*cnt R m)*(16*cnt R m))*Fourth T := by
  have h₁ := OrderedRing.mul_pos hT hT
  have h₂ : 0 < Fourth T := OrderedRing.mul_pos h₁ h₁
  have h₃ := OrderedRing.mul_pos (by grind : 0 < 128*r) h₂
  obtain ⟨k,hk⟩ := h _ h₃
  let m := k+16
  have hm : 16 ≤ m := by unfold m; omega
  refine ⟨m,hm,?_⟩
  have hs := cnt_mono (R := R) hm
  rw [(cnt_constants (R := R)).1] at hs
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right
    (by grind : 1 ≤ cnt R m) (by grind : 0 ≤ cnt R m)
  have h₅ := cnt_mono (R := R) (by unfold m; omega : k ≤ m)
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_left
    (by grind : cnt R k ≤ (16*cnt R m)*(16*cnt R m)) (by grind : 0 ≤ 128*r*Fourth T)
  rw [← mul_cnt] at hk
  grind

theorem choose_width (m : Nat) :
    ∃ ε : R, 0 < ε ∧ 2*ε < 1 ∧ 100^((16*m)*(16*m))*(8*ε) < 1 := by
  let K : R := 100^((16*m)*(16*m))
  have hk : 1 ≤ K := by
    suffices h : ∀ n : Nat, 1 ≤ (100:R)^n from h _
    intro n
    induction n with
    | zero => grind
    | succ n ih =>
      have hh : (100:R)^(n+1) = 100^n*100 := by grind
      grind
  let ε := 1/(16*K)
  have he : ε*(16*K)=1 := Field.div_mul_cancel (by grind)
  have hp : 0 < ε := by
    apply Classical.byContradiction
    intro hn
    have hh := OrderedRing.mul_le_mul_of_nonneg_right (by grind : ε ≤ 0)
      (by grind : 0 ≤ 16*K)
    grind
  have hh := OrderedRing.mul_le_mul_of_nonneg_right hk (by grind : 0 ≤ ε)
  refine ⟨ε,hp,by grind,?_⟩
  change K*(8*ε) < 1
  grind

theorem width_id (H ε : R) : 32*width H ε=H*(ε*ε) := by
  have h₁ : H*ε/8*8=H*ε := Field.div_mul_cancel (by grind)
  have h₂ : width H ε*4=H*ε/8*ε := Field.div_mul_cancel (by grind)
  have h₃ := congrArg (fun x => x*ε) h₁
  grind

/-- In particular, every fixed target δ admits one positive relative
width c and one size threshold m. They apply simultaneously for every
configuration size, center z, and far scale H. -/
theorem uniform_wide (hn : PositiveRoots R) (ha : Accumulates R)
    {δ : R} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ (m : Nat) (c : R), 16 ≤ m ∧ 0 < c ∧
    ∀ (L : List V) (marks : List I), m ≤ L.length →
    ∀ (x y : V → R) (z H : R) (w : I → Quad V),
    Cap L x y → 0 < H →
    (∀ e ∈ marks, Wide L x y z H (H*c) (w e).a (w e).b (w e).c (w e).d) →
    PairUnique marks w → marks.Nodup → L.Nodup →
    cnt R marks.length < δ*(cnt R L.length*cnt R L.length) := by
  let r := δ/50331648
  have hr : r*50331648=δ := Field.div_mul_cancel (by grind)
  have hr' : 0 < r := by grind
  let p := r*r*r
  let γ := (p*p)*((p*p)*(p*p))
  have par := parameters hr' (by grind : 128*r ≤ 1) (by grind : (1:R) ≤ 1)
    (p := p) (γ := γ) (G := 1+γ) rfl rfl rfl
  obtain ⟨n,hn'⟩ := ha _ par.gpos
  obtain ⟨m,hm,hbig⟩ := choose_m ha (threshold_bound par n).1 hr'
  obtain ⟨ε,hε,he,hsmall⟩ := choose_width (R := R) m
  let c := width 1 ε
  have hc : 0 < c := by
    have h₁ : 32*c=1*(ε*ε) := width_id _ _
    have h₂ := OrderedRing.mul_pos hε hε
    grind
  refine ⟨m,c,hm,hc,?_⟩
  intro L marks hsz x y z H w hcap hH hw hpair hnd hL
  have hid : H*c = width H ε := by
    have h₁ : 32*c=1*(ε*ε) := width_id _ _
    have h₂ := width_id H ε
    have h₃ := congrArg (fun x => H*x) h₁
    grind
  rw [hid] at hw
  have h := wide_bound L marks hn hr' (by grind) (p := p) rfl rfl hn'
    hm hsz hbig x y z H ε w hcap hH hε he hsmall hw hpair hnd hL
  rw [← hr]
  grind

end CapWide101

#print axioms CapWide101.cnt_mul
#print axioms CapWide101.cnt_mono
#print axioms CapWide101.uniform_exists
#print axioms CapWide101.uniform_total
#print axioms CapWide101.exclusion
#print axioms CapWide101.wide_bound
#print axioms CapWide101.choose_m
#print axioms CapWide101.choose_width
#print axioms CapWide101.uniform_wide
