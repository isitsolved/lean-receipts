import K0Product104
import K1Weighted104

/-! K1 on sequence spaces.  A positive internal lower subset would
force a nonvanishing incidence density in a diffuse finite subgraph,
which the finite weighted grid lemma rules out. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.K1 Erdos104.OrderDet
open scoped Classical
noncomputable section

variable {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    {U : Ultrafilter ℕ} {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)}
    {H : Set (Space (ProdSeq X Y))}

def left_null (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n))
    (H : Set (Space (ProdSeq X Y))) (R : ∀ n, X n → X n → Prop) :=
  ∀ z ∈ H, val U μ (fun n => R n (z n).1) ≤ 0

def right_null (U : Ultrafilter ℕ) (ν : ∀ n, Law (Y n))
    (H : Set (Space (ProdSeq X Y))) (S : ∀ n, Y n → Y n → Prop) :=
  ∀ z ∈ H, val U ν (fun n => S n (z n).2) ≤ 0

theorem vanishes {R : ∀ n, X n → X n → Prop} {S : ∀ n, Y n → Y n → Prop}
    (rows : left_null U μ H R) (cols : right_null U ν H S)
    (grid : ∀ A : Code (ProdSeq X Y), event U A ⊆ H →
      ∀ᶠ n in U.toFilter, Forbidden (fun i j => A n (i,j)) (R n) (S n)) :
    mass U (pairLaw μ ν) H = 0 := by
  apply le_antisymm _ (nn U _ _)
  apply csSup_le ⟨_,vals_zero U _ H⟩
  rintro r ⟨A,a,rfl⟩
  have b (κ : ℝ) (k : 0 < κ) : val U (pairLaw μ ν) A ^ 9 ≤ 6*κ := by
    let Small : Code (ProdSeq X Y) := fun n z =>
      (μ n).mass (R n z.1) ≤ κ ∧ (ν n).mass (S n z.2) ≤ κ
    have t : event U A ⊆ event U Small := by
      intro z hz
      have p := (converges U μ _).eventually_lt_const ((rows z (a hz)).trans_lt k)
      have q := (converges U ν _).eventually_lt_const ((cols z (a hz)).trans_lt k)
      exact (p.and q).mono fun _ h => ⟨h.1.le,h.2.le⟩
    apply le_of_tendsto_of_tendsto ((converges U (pairLaw μ ν) A).pow 9) tendsto_const_nhds
    filter_upwards [event_reflect U t,grid A a] with n s h
    change (independent (μ n) (ν n)).mass (A n) ^ 9 ≤ _
    rw [iterated]
    exact thin_on (μ n) (ν n) h k.le (fun i j e => (s (i,j) e).1)
      (fun i j e => (s (i,j) e).2)
  by_contra! g
  have p := pow_pos g 9
  linarith only [b _ (by positivity : 0 < val U (pairLaw μ ν) A^9/12),p]

variable {K : ℕ → Type} [∀ n, Field (K n)]

def clustered (v : ∀ n, LocalOrder (K n)) (p : ∀ n, X n → K n × K n)
    (b t : ℕ → ℝ) : ∀ n, X n → X n → Prop :=
  fun n i j => (v n).inside (b n+t n) ((p n i).1-(p n j).1)

/-- Actual, unnormalized thresholds. A window is required only for each
sequence of pairs individually, not uniformly over a finite graph. -/
theorem diameter_null {v : ∀ n, LocalOrder (K n)}
    {p : ∀ n, X n → K n × K n} {q : ∀ n, Y n → K n × K n}
    {b t r h : ℕ → ℝ}
    (two : ∀ᶠ n in U.toFilter, ¬(v n).inside 0 2)
    (slack : ∀ᶠ n in U.toFilter, t n + 2*r n ≤ h n)
    (window : ∀ z ∈ H, ∀ᶠ n in U.toFilter,
      (v n).filter.high (b n-r n) ((p n (z n).1).1-(q n (z n).2).1) ∧
      ¬(v n).inside (b n+r n) ((p n (z n).1).1-(q n (z n).2).1) ∧
      (v n).inside (2*h n) (((p n (z n).1).1-(q n (z n).2).1) *
        ((p n (z n).1).2-(q n (z n).2).2)-4))
    (rows : left_null U μ H (clustered v p b t))
    (cols : right_null U ν H (clustered v q b t)) :
    mass U (pairLaw μ ν) H = 0 := by
  apply vanishes rows cols
  intro A a
  let GoodEdge : Code (ProdSeq X Y) := fun n z =>
    (v n).filter.high (b n-r n) ((p n z.1).1-(q n z.2).1) ∧
    ¬(v n).inside (b n+r n) ((p n z.1).1-(q n z.2).1) ∧
    (v n).inside (2*h n) (((p n z.1).1-(q n z.2).1)*((p n z.1).2-(q n z.2).2)-4)
  have incl : event U A ⊆ event U GoodEdge := fun z hz => window z (a hz)
  filter_upwards [two,slack,event_reflect U incl] with n m k inc
  exact band (p n) (q n) (b:=b n) m k (fun i j hj => inc (i,j) hj)

/-- Strict standard cut: there is a fixed positive margin at U-many
indices.  In particular this is not the internal event at the endpoint. -/
def High (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (a : ℝ) (z : Space K) :=
  ∃ s : ℝ, a < s ∧ ∀ᶠ n in U.toFilter, (v n).inside (m n+s*h n) (z n)

/-- Closed standard cut. Equality at the threshold is retained. -/
def ClosedCut (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (a : ℝ) (z : Space K) :=
  ∀ s : ℝ, s < a → ∀ᶠ n in U.toFilter, (v n).inside (m n+s*h n) (z n)

def Exact (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (a : ℝ) (z : Space K) := ClosedCut U v m h a z ∧ ¬ High U v m h a z

def diskAt (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (a : ℝ) (p : ∀ n, X n → K n × K n) (i : Space X) : Set (Space X) :=
  {j | High U v m h a (fun n => (p n (i n)).1 - (p n (j n)).1)}

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] in
theorem fine_inclusion (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (p : ∀ n, X n → K n × K n) (i : Space X) {a t s : ℝ} (lt : t < s) :
    event U (fun n => clustered v p (fun n => m n+a*h n) (fun n => s*h n) n (i n)) ⊆
      diskAt U v m h (a+t) p i := by
  intro j hj
  refine ⟨a+s,by linarith only [lt],?_⟩
  simp only [add_mul,← add_assoc]
  exact hj

/-- Limit K1, including standard depth exactly two for the near-diameter
difference. Only the original internal strict event is required. -/
theorem diffuse_impossible {v : ∀ n, LocalOrder (K n)}
    {p : ∀ n, X n → K n × K n} {q : ∀ n, Y n → K n × K n}
    {m h : ℕ → ℝ} {a t C : ℝ} {σ : ∀ n, Law (ProdSeq X Y n)}
    (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 ≤ C)
    (two : ∀ᶠ n in U.toFilter, ¬(v n).inside 0 2)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) (lt : t < 1)
    (axis : ∀ z ∈ H, Exact U v m h a
      (fun n => (p n (z n).1).1-(q n (z n).2).1))
    (nearby : ∀ z ∈ H, ∀ᶠ n in U.toFilter, (v n).inside (2*h n)
      (((p n (z n).1).1-(q n (z n).2).1)*((p n (z n).1).2-(q n (z n).2).2)-4))
    (rows : ∀ z ∈ H, mass U μ (diskAt U v m h (a+t) p (lift (fst X Y) z)) = 0)
    (cols : ∀ z ∈ H, mass U ν (diskAt U v m h (a+t) q (lift (snd X Y) z)) = 0) :
    mass U σ H = 0 := by
  let s := (1+t)/2
  let r := (1-t)/4
  have ts : t < s := by unfold s; linarith only [lt]
  have rp : 0 < r := by unfold r; linarith only [lt]
  have w : s+2*r=1 := by unfold s r; ring
  let B := fun n => m n+a*h n
  let T := fun n => s*h n
  let R := fun n => r*h n
  have e : mass U (pairLaw μ ν) H = 0 := by
    apply diameter_null (p:=p) (q:=q) (b:=B) (t:=T) (r:=R) (h:=h) two
    · exact pos.mono fun n _ => by
        unfold R T
        linarith only [congrArg (fun x => x*h n) w]
    · intro z hz
      have f := (axis z hz).1 (a-r) (by linarith only [rp])
      have g := Ultrafilter.eventually_not.mpr
        (fun t' => (axis z hz).2 ⟨a+r,by linarith only [rp],t'⟩)
      filter_upwards [f,g,nearby z hz] with n x y u
      unfold B R
      rw [show m n+a*h n-r*h n=m n+(a-r)*h n by ring,
        show m n+a*h n+r*h n=m n+(a+r)*h n by ring]
      exact ⟨x.imp_right le_of_lt,y,u⟩
    · intro z hz
      exact (below μ (fine_inclusion U v m h p (lift (fst X Y) z) (a:=a) ts)).trans
        (rows z hz).le
    · intro z hz
      exact (below ν (fine_inclusion U v m h q (lift (snd X Y) z) (a:=a) ts)).trans
        (cols z hz).le
  have k := dom.mass_le hc H
  rw [e,mul_zero] at k
  exact le_antisymm k (nn U σ H)

end
end Erdos104.Sandwich
#print axioms Erdos104.Sandwich.diffuse_impossible
