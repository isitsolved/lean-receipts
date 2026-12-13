import K0Depths104
/-! Standard-cut algebra on the actual valued sequences. Opposite
coordinate offsets cancel exactly, avoiding formal residues. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
noncomputable section
variable {K : ℕ → Type} [∀ n, Field (K n)] {U : Ultrafilter ℕ}
    {v : ∀ n, LocalOrder (K n)} {m k h : ℕ → ℝ}
    {a b t : ℝ} {x y z w : Space K}

theorem High.congr (g : High U v m h a x) (e : ∀ᶠ n in U.toFilter, x n = y n) :
    High U v m h a y := by
  obtain ⟨s,p,u⟩ := g
  refine ⟨s,p,?_⟩
  filter_upwards [u,e] with n j l
  rwa [← l]

theorem ClosedCut.congr (g : ClosedCut U v m h a x) (e : ∀ᶠ n in U.toFilter, x n = y n) :
    ClosedCut U v m h a y := by
  intro s p
  filter_upwards [g s p,e] with n j l
  rwa [← l]

theorem High.lower (g : High U v m h a x) (l : b ≤ a) :
    High U v m h b x := by
  obtain ⟨s,p,u⟩ := g
  exact ⟨s,l.trans_lt p,u⟩

theorem ClosedCut.lower (g : ClosedCut U v m h a x) (l : b ≤ a) :
    ClosedCut U v m h b x := fun s j => g s (j.trans_le l)

theorem ClosedCut.above (g : ClosedCut U v m h a x) (l : b < a) :
    High U v m h b x := by
  obtain ⟨s,t,u⟩ := exists_between l
  exact ⟨s,t,g s u⟩

theorem high_zero : High U v m h a (0 : Space K) := Near.zero (d:=.strict)

theorem High.sub (g : High U v m h a x) (j : High U v m h a y)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) : High U v m h a (x-y) :=
  Near.sub (d:=.strict) pos g j

theorem ClosedCut.sub (g : ClosedCut U v m h a x) (j : ClosedCut U v m h a y)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) : ClosedCut U v m h a (x-y) :=
  Near.sub (d:=.closed) pos g j

theorem High.closed (g : High U v m h a x) (pos : ∀ᶠ n in U.toFilter, 0 < h n) :
    ClosedCut U v m h a x := by
  obtain ⟨s,p,u⟩ := g
  intro t l
  filter_upwards [u,pos] with n j hp
  exact inside_mono (add_le_add le_rfl (mul_le_mul_of_nonneg_right (l.trans p).le hp.le)) j

theorem High.scale (g : High U v m h a x) (j : ClosedCut U v k h b y) :
    High U v (m+k) h (a+b) (x*y) := by
  obtain ⟨s,p,u⟩ := g
  let r := b - (s-a)/2
  refine ⟨s+r,by unfold r; linarith only [p],?_⟩
  filter_upwards [u,j r (by unfold r; linarith only [p])] with n e f
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [show m n + k n + (s+r)*h n = m n + s*h n + (k n + r*h n) by ring]
  exact K1.scale e (f.imp_right le_of_lt)

theorem High.peel (g : High U v (m+k) h (a+b) (x*y)) (j : ¬ High U v k h b y) :
    High U v m h a x := by
  obtain ⟨s,p,u⟩ := g
  let t := (s-a-b)/2
  have l : 0 < t := by unfold t; linarith only [p]
  refine ⟨a+t,by linarith only [l],?_⟩
  have f := Ultrafilter.eventually_not.mpr
    (fun e => j ⟨b+t,by linarith only [l],e⟩)
  filter_upwards [u,f] with n e w
  by_contra r
  apply K1.away_mul r w
  rw [show m n + (a+t)*h n + (k n + (b+t)*h n) = m n + k n + s*h n by unfold t; ring]
  exact e

theorem ClosedCut.scale (g : ClosedCut U v m h a x) (j : ClosedCut U v k h b y) :
    ClosedCut U v (m+k) h (a+b) (x*y) := by
  intro s l
  let t := (a+b-s)/2
  have p : 0 < t := by unfold t; linarith only [l]
  filter_upwards [g (a-t) (by linarith only [p]),j (b-t) (by linarith only [p])] with n e f
  simp only [Pi.add_apply,Pi.mul_apply]
  rw [show m n + k n + s*h n = m n + (a-t)*h n + (k n + (b-t)*h n) by unfold t; ring]
  exact K1.scale e (f.imp_right le_of_lt)

theorem High.mul_nonhigh (g : High U v m h a x) (j : ¬ High U v k h b y)
    (e : ∀ᶠ n in U.toFilter, y n * z n = x n) :
    High U v (m-k) h (a-b) z := by
  apply High.peel (y:=y) _ j
  rw [sub_add_cancel,sub_add_cancel]
  exact g.congr (e.mono fun n t => (mul_comm _ _).trans t |>.symm)

theorem High.swap (g : High U v m h a (x-y)) (pos : ∀ᶠ n in U.toFilter, 0 < h n) :
    High U v m h a (y-x) := by
  simpa only [zero_sub,neg_sub] using high_zero.sub g pos

theorem High.trans (g : High U v m h a (x-y)) (j : High U v m h a (y-z))
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) :
    High U v m h a (x-z) := by
  simpa only [sub_sub_sub_cancel_right] using g.sub (j.swap pos) pos

theorem High.error_transport (le : t < 2) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (u : ¬High U v m h a x) (w' : ClosedCut U v (-m) h (-a) w)
    (e : ∀ᶠ n in U.toFilter, (v n).inside (2*h n) (x n*y n-4))
    (f : ∀ᶠ n in U.toFilter, (v n).inside (2*h n) (z n*w n-4))
    (g : High U v m h (a+t) (x-z)) :
    High U v (-m) h (-a+t) (y-w) := by
  have b : High U v 0 h t (x*y-z*w) := by
    refine ⟨2,le,?_⟩
    filter_upwards [e,f] with n p q
    simpa only [sub_sub_sub_cancel_right,Pi.zero_apply,zero_add,Pi.sub_apply,Pi.mul_apply]
      using inside_sub p q
  have j := g.scale w'
  rw [add_neg_cancel,show a+t+-a=t by ring] at j
  have r : High U v 0 h t ((y-w)*x) := by
    rw [show (y-w)*x = x*y-z*w-(x-z)*w by ring]
    exact b.sub j pos
  apply High.peel (y:=x) _ u
  rw [neg_add_cancel,show -a+t+a=t by ring]
  exact r

variable {X Y : ℕ → Type} {p q : ∀ n, X n → K n} {r s : ∀ n, Y n → K n}
    {H : Set (Space (ProdSeq X Y))}

theorem label_high {i j : Space X} (pos : ∀ᶠ n in U.toFilter, 0 < h n) :
    label U v m h .strict a p i = label U v m h .strict a p j ↔
    High U v m h a (lift p i-lift p j) :=
  ball_eq (d:=.strict) pos _ _

theorem col_rigid (pos : ∀ᶠ n in U.toFilter, 0 < h n) (lt : t < 2)
    (inc : H ⊆ event U (nearFour v h p q r s) ∩ Twin U v m h p q r s a) (y : Space Y)
    (i : Space X) (hi : i ∈ col H y) (j : Space X) (hj : j ∈ col H y)
    (e : label U v m h .strict (a+t) p i = label U v m h .strict (a+t) p j) :
    label U v (-m) h .strict (-a+t) q i = label U v (-m) h .strict (-a+t) q j := by
  have u := inc (show (fun n => (i n,y n)) ∈ H from hi)
  have w := inc (show (fun n => (j n,y n)) ∈ H from hj)
  have b := High.error_transport (x:=lift p i-lift r y) (y:=lift q i-lift s y)
    (z:=lift p j-lift r y) (w:=lift q j-lift s y) (m:=m) (a:=a) (v:=v)
    lt pos u.2.1.2 w.2.2.1 u.1 w.1 (by rw [sub_sub_sub_cancel_right]; exact (label_high pos).mp e)
  rw [sub_sub_sub_cancel_right] at b
  exact (label_high pos).mpr b

theorem row_rigid (pos : ∀ᶠ n in U.toFilter, 0 < h n) (lt : t < 2)
    (inc : H ⊆ event U (nearFour v h p q r s) ∩ Twin U v m h p q r s a) (x : Space X)
    (i : Space Y) (hi : i ∈ row H x) (j : Space Y) (hj : j ∈ row H x)
    (e : label U v m h .strict (a+t) r i = label U v m h .strict (a+t) r j) :
    label U v (-m) h .strict (-a+t) s i = label U v (-m) h .strict (-a+t) s j := by
  have u := inc (show (fun n => (x n,i n)) ∈ H from hi)
  have w := inc (show (fun n => (x n,j n)) ∈ H from hj)
  have b := High.error_transport (x:=lift p x-lift r i) (y:=lift q x-lift s i)
    (z:=lift p x-lift r j) (w:=lift q x-lift s j) (m:=m) (a:=a) (v:=v)
    lt pos u.2.1.2 w.2.2.1 u.1 w.1 (by rw [sub_sub_sub_cancel_left]; exact (label_high pos).mp e.symm)
  rw [sub_sub_sub_cancel_left] at b
  exact ((label_high pos).mpr b).symm

theorem flip_twin
    (inc : H ⊆ event U (nearFour v h p q r s) ∩ Twin U v m h p q r s a) :
    H ⊆ event U (nearFour v h q p s r) ∩ Twin U v (-m) h q p s r (-a) := by
  intro x e
  have z := inc e
  constructor
  · exact z.1.mono fun n k => by
      simp only [nearFour,mul_comm (delta q s n (x n))]
      exact k
  · unfold Twin
    change x ∈ atDepth U v (-m) h (delta q s) (-a) ∩ atDepth U v (- -m) h (delta p r) (- -a)
    rw [neg_neg,neg_neg]
    exact ⟨z.2.2,z.2.1⟩

theorem col_rigid_iff (pos : ∀ᶠ n in U.toFilter, 0 < h n) (lt : t < 2)
    (inc : H ⊆ event U (nearFour v h p q r s) ∩ Twin U v m h p q r s a) (y : Space Y)
    (i : Space X) (hi : i ∈ col H y) (j : Space X) (hj : j ∈ col H y) :
    label U v m h .strict (a+t) p i = label U v m h .strict (a+t) p j ↔
    label U v (-m) h .strict (-a+t) q i = label U v (-m) h .strict (-a+t) q j := by
  refine ⟨col_rigid pos lt inc y i hi j hj, ?_⟩
  simpa only [neg_neg] using col_rigid pos lt (flip_twin inc) y i hi j hj

theorem row_rigid_iff (pos : ∀ᶠ n in U.toFilter, 0 < h n) (lt : t < 2)
    (inc : H ⊆ event U (nearFour v h p q r s) ∩ Twin U v m h p q r s a) (x : Space X)
    (i : Space Y) (hi : i ∈ row H x) (j : Space Y) (hj : j ∈ row H x) :
    label U v m h .strict (a+t) r i = label U v m h .strict (a+t) r j ↔
    label U v (-m) h .strict (-a+t) s i = label U v (-m) h .strict (-a+t) s j := by
  refine ⟨row_rigid pos lt inc x i hi j hj, ?_⟩
  simpa only [neg_neg] using row_rigid pos lt (flip_twin inc) x i hi j hj

end
end Erdos104.Sandwich
