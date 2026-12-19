import CapPlaneAD101

namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1200000
variable {F α ι ω : Type} [Field F]
  {V : List α} {X : α → ι → F} {P : List ω} {v : ω → Place F}
  {h : ω → α → Int} {G : ω → α → α → Nat} {H : Nat}
  {e : Quad α} {E : List (Quad α)} {a b c : α} {r : F}

def pole (w : Place F) (x : F) : Nat := (-(w.ord x)).toNat
def height (P : List ω) (v : ω → Place F) (x : F) := mass P (fun w => pole (v w) x)


theorem wedge_ord (p : Points V X P v h G H) {w : ω} (hw : w ∈ P)
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (ha' : a ≠ c) (hb' : b ≠ c)
    (hr : r ≠ 0)
    (hrel : ∀ i j, wedge (X b) (X c) i j = r * wedge (X a) (X c) i j) :
    (v w).ord r + (G w a c:Int) + h w a = (G w b c:Int) + h w b := by
  obtain ⟨i,j,ha0,hao⟩ := p.attain w hw a ha c hc ha'
  obtain ⟨k,l,hb0,hbo⟩ := p.attain w hw b hb c hc hb'
  have hb1 := p.lower w hw b hb c hc i j
  rw [hrel] at hb1
  have ht := hb1.resolve_left (by grind)
  rw [(v w).prod _ _ hr ha0] at ht
  rw [hrel] at hb0 hbo
  have hn : wedge (X a) (X c) k l ≠ 0 := by grind
  have ht' := (p.lower w hw a ha c hc k l).resolve_left hn
  rw [(v w).prod _ _ hr hn] at hbo
  omega

theorem gain_minor {s : F} (hg : ∀ i, X b i = r * X a i + s * X c i) :
    ∀ i j, wedge (X b) (X c) i j = r * wedge (X a) (X c) i j := by
  intro i j
  unfold wedge
  rw [hg i,hg j]
  grind

theorem gain_ne (p : Points V X P v h G H) (hb : b ∈ V) (hc : c ∈ V) (hne : b ≠ c)
    {s : F} (hg : ∀ i, X b i = r * X a i + s * X c i) : r ≠ 0 := by
  obtain ⟨i,j,hn⟩ := p.separate b hb c hc hne
  rw [gain_minor hg] at hn
  grind

/-- Affine representatives C=(1-r)A+rB and the direction of A,B.
The second relation follows by writing D as a scalar multiple of B-A. -/
structure AffineEdge (X : α → ι → F) (e : Quad α) (r : F) : Prop where
  relation : ∀ i, X e.c i = r * X e.b i + (1-r) * X e.a i
  direction : ∀ i j, wedge (X e.b) (X e.d) i j = wedge (X e.a) (X e.d) i j

theorem affine_data (X : α → ι → F) (e : Quad α) (r c : F)
    (hr : ∀ i, X e.c i = (1-r) * X e.a i + r * X e.b i)
    (hd : ∀ i, X e.d i = c * (X e.b i - X e.a i)) : AffineEdge X e r := by
  constructor
  · intro i
    rw [hr]; grind
  · intro i j
    unfold wedge
    rw [hd i,hd j]
    grind

theorem affine_dir (he : AffineEdge X e r) :
    ∀ i j, wedge (X e.c) (X e.d) i j = 1 * wedge (X e.b) (X e.d) i j := by
  intro i j
  have ht : wedge (X e.c) (X e.d) i j =
      r * wedge (X e.b) (X e.d) i j + (1-r) * wedge (X e.a) (X e.d) i j := by
    unfold wedge
    rw [he.relation i,he.relation j]
    grind
  rw [ht,←he.direction]
  grind

theorem affine_order (p : Points V X P v h G H)
    (hp : proper e) (hv : e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    (he : AffineEdge X e r) {w : ω} (hw : w ∈ P) :
    (v w).ord r = (G w e.a e.c : Int) + G w e.b e.d - ((G w e.a e.b : Int) + G w e.c e.d) := by
  simp only [proper,List.nodup_cons,List.mem_cons,List.not_mem_nil,_root_.not_or] at hp
  obtain ⟨ha,hb,hc,hd⟩ := hv
  have hca : e.c ≠ e.a := Ne.symm hp.1.2.1
  have hba : e.b ≠ e.a := Ne.symm hp.1.1
  have hbd : e.b ≠ e.d := hp.2.1.2.1
  have hcd : e.c ≠ e.d := hp.2.2.1.1
  have hr := gain_ne p hc ha hca he.relation
  have h₁ := wedge_ord p hw hb hc ha hba hca hr (gain_minor he.relation)
  have h₂ := wedge_ord p hw hb hc hd hbd hcd (r:=(1:F)) (by grind) (affine_dir he)
  rw [(p.close w hw).sym e.b hb e.a ha,(p.close w hw).sym e.c hc e.a ha] at h₁
  rw [(v w).one] at h₂
  omega

theorem affine_pole (p : Points V X P v h G H)
    (hp : proper e) (hv : e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    (he : AffineEdge X e r) {w : ω} (hw : w ∈ P) :
    pole (v w) r ≤ Q (G w) e := by
  rw [pole,affine_order p hp hv he hw]
  simp only [Q]
  omega

theorem affine_sum (p : Points V X P v h G H) (ratio : Quad α → F)
    (hp : ∀ e ∈ E, proper e)
    (hv : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    (he : ∀ e ∈ E, AffineEdge X e (ratio e)) :
    mass E (fun e => height P v (ratio e)) ≤ totalCost .complementary P G E := by
  unfold height
  rw [mass_comm]
  exact mass_mono fun _ hw => mass_mono fun e hm => affine_pole p (hp e hm) (hv e hm) (he e hm) hw


def inner (e : Quad α) (a b : α) := (a,b) ∈ edges e ∨ (b,a) ∈ edges e

def lo (g : α → α → Nat) (e : Quad α) :=
  min (min (g e.a e.b) (g e.c e.d)) (min (min (g e.a e.c) (g e.b e.d)) (min (g e.a e.d) (g e.b e.c)))
def hi (g : α → α → Nat) (e : Quad α) :=
  max (max (g e.a e.b) (g e.c e.d)) (max (max (g e.a e.c) (g e.b e.d)) (max (g e.a e.d) (g e.b e.c)))

theorem direct_data (hp : proper e)
    (hv : e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V) (he : (a,b) ∈ edges e) :
    a ∈ V ∧ b ∈ V ∧ a ≠ b := by
  simp [proper] at hp
  simp [edges] at he
  grind

theorem inner_data (hp : proper e)
    (hv : e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V) (he : inner e a b) :
    a ∈ V ∧ b ∈ V ∧ a ≠ b := by
  rcases he with he|he
  · exact direct_data hp hv he
  · obtain ⟨h₁,h₂,hn⟩ := direct_data hp hv he
    exact ⟨h₂,h₁,hn.symm⟩

theorem direct_range (g : α → α → Nat) (he : (a,b) ∈ edges e) :
    lo g e ≤ g a b ∧ g a b ≤ hi g e := by
  simp [edges] at he
  unfold lo hi
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp <;> omega

theorem inner_range {g : α → α → Nat} (hc : Close V g)
    (ha : a ∈ V) (hb : b ∈ V) (he : inner e a b) :
    lo g e ≤ g a b ∧ g a b ≤ hi g e := by
  rcases he with he|he
  · exact direct_range g he
  · rw [hc.sym _ ha _ hb]; exact direct_range g he

/-- An arc names its actual witness e and the third endpoint c, so parallel
arcs are allowed.  Inverse gains use the reversed scalar equation. -/
inductive Walk (X : α → ι → F) (E : List (Quad α)) :
    α → α → F → List (Quad α) → Prop where
  | nil (a : α) : Walk X E a a 1 []
  | cons {a b c d : α} {r s z : F} {e : Quad α} {t : List (Quad α)} :
      e ∈ E → inner e a c → inner e b c →
      (∀ i, X b i = r * X a i + s * X c i) →
      Walk X E b d z t → Walk X E a d (r*z) (e::t)

theorem walk_nonzero (p : Points V X P v h G H)
    (hp : ∀ e ∈ E, proper e)
    (hv : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    {z : F} {t : List (Quad α)} (hw : Walk X E a b z t) : z ≠ 0 := by
  induction hw with
  | nil => grind
  | @cons a b c _ r s _ e _ hm _ hbc hg _ ih =>
    obtain ⟨hb,hc,hne⟩ := inner_data (hp e hm) (hv e hm) hbc
    have hr := gain_ne p hb hc hne hg
    grind

theorem walk_bound (p : Points V X P v h G H)
    (hp : ∀ e ∈ E, proper e)
    (hv : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    {z : F} {t : List (Quad α)} (walk : Walk X E a b z t) {w : ω} (hw : w ∈ P) :
    -(mass t (R (G w)):Int) ≤ (v w).ord z + h w a - h w b ∧
     (v w).ord z + h w a - h w b ≤ (mass t (R (G w)):Int) := by
  induction walk with
  | nil =>
    rw [(v w).one,mass_nil]
    omega
  | @cons a b c d r s z e t hm hac hbc hg wt ih =>
    obtain ⟨ha,hc,hna⟩ := inner_data (hp e hm) (hv e hm) hac
    obtain ⟨hb,_,hnb⟩ := inner_data (hp e hm) (hv e hm) hbc
    have hr := gain_ne p hb hc hnb hg
    have hz := walk_nonzero p hp hv wt
    have hg' := wedge_ord p hw ha hb hc hna hnb hr (gain_minor hg)
    have h₁ := inner_range (p.close w hw) ha hc hac
    have h₂ := inner_range (p.close w hw) hb hc hbc
    rw [mass_cons,(v w).prod _ _ hr hz,show R (G w) e = hi (G w) e - lo (G w) e by rfl]
    omega

theorem walk_subset {z : F} {t : List (Quad α)} (walk : Walk X E a b z t) :
    ∀ e ∈ t, e ∈ E := by
  induction walk with
  | nil => simp
  | cons hm _ _ _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hm
    · exact ih _ he

def rangeCost (P : List ω) (G : ω → α → α → Nat) (e : Quad α) :=
  mass P (fun w => R (G w) e)

theorem cycle_height (p : Points V X P v h G H)
    (hp : ∀ e ∈ E, proper e)
    (hv : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    {z : F} {t : List (Quad α)} (walk : Walk X E a a z t) :
    height P v z ≤ mass t (rangeCost P G) := by
  unfold rangeCost
  rw [mass_comm]
  apply mass_mono
  intro w hw
  have h := (walk_bound p hp hv walk hw).1
  change pole (v w) z ≤ mass t (R (G w))
  rw [pole]
  omega

theorem short_gain (p : Points V X P v h G H)
    (hp : ∀ e ∈ E, proper e)
    (hv : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    {z : F} {t : List (Quad α)} (walk : Walk X E a a z t)
    (B : Nat) (hb : ∀ e ∈ t, rangeCost P G e ≤ B) :
    height P v z ≤ t.length*B := by
  rw [←mass_const]
  exact Nat.le_trans (cycle_height p hp hv walk) (mass_mono hb)

theorem cycle_zero (p : Points V X P v h G H)
    (hp : ∀ e ∈ E, proper e)
    (hv : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    {z : F} {t : List (Quad α)} (walk : Walk X E a a z t)
    (hz : ∀ e ∈ t, rangeCost P G e = 0) : z ≠ 0 ∧ ∀ w ∈ P, (v w).ord z = 0 := by
  refine ⟨walk_nonzero p hp hv walk,?_⟩
  intro w hw
  have ht : mass t (R (G w)) = 0 := by
    apply mass_zero
    intro e he
    have hl := mass_elem hw (fun u => R (G u) e)
    have h0 := hz e he
    unfold rangeCost at h0
    exact Nat.eq_zero_of_le_zero (Nat.le_trans hl (Nat.le_of_eq h0))
  have h := walk_bound p hp hv walk hw
  rw [ht] at h
  omega

def keep (E : List (Quad α)) (P : List ω) (G : ω → α → α → Nat) :=
  E.filter (fun e => decide (rangeCost P G e = 0))

theorem keep_loss (E : List (Quad α)) (P : List ω) (G : ω → α → α → Nat) :
    E.length - (keep E P G).length ≤ totalCost .six P G E := by
  unfold totalCost
  rw [mass_comm]
  change E.length - (keep E P G).length ≤ mass E (rangeCost P G)
  induction E with
  | nil => simp
  | cons e E ih =>
    change (e::E).length - (keep (e::E) P G).length ≤ _
    by_cases h : rangeCost P G e = 0
    · simp [keep,h] at ih ⊢
      exact ih
    · simp [keep,h] at ih ⊢
      omega

theorem kept_cycles (p : Points V X P v h G H)
    (hp : ∀ e ∈ E, proper e)
    (hv : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    {z : F} {t : List (Quad α)} (walk : Walk X (keep E P G) a a z t) :
    z ≠ 0 ∧ ∀ w ∈ P, (v w).ord z = 0 := by
  apply cycle_zero p
    (fun e he => hp e (List.mem_filter.mp he).1)
    (fun e he => hv e (List.mem_filter.mp he).1) walk
  intro e he
  exact of_decide_eq_true (List.mem_filter.mp (walk_subset walk e he)).2

theorem affine_arithmetic {n A q C : Nat} (hn : 0 < n) (hq : 0 < q) (hA : q*n ≤ A)
    (upper : n*H ≤ C*(q*n+A)) (lower : (2*C+1)*A ≤ n*H) : False := by
  have h1 := Nat.mul_le_mul_left C (Nat.add_le_add_right hA A)
  have h2 : C*(A+A) = 2*C*A := by grind
  have h3 := Nat.mul_pos hq hn
  rw [Nat.succ_mul] at lower
  omega

theorem fixed_arithmetic {n A L C : Nat} (hc : 0 < C)
    (upper : n*H ≤ C*(n+A)) (lower : (L+1)*C*A ≤ n*H) : L*A ≤ n := by
  have h := Nat.le_trans lower upper
  rw [Nat.mul_comm (L+1) C,Nat.mul_assoc] at h
  have h' := Nat.le_of_mul_le_mul_left h hc
  rw [Nat.succ_mul] at h'
  omega


/-- The finite incidence input for AD.  In the affine application use the
complementary range, in the homogeneous application all six distances. -/
structure DispersionInput (V : List α) (X : α → XYZ → F) (E : List (Quad α))
    (P : List ω) (G : ω → α → α → Nat) (mode : Mode) (M D : Nat) : Prop where
  hD : 2 ≤ D
  hn : D^10 ≤ V.length
  nv : V.Nodup
  ne : E.Nodup
  properE : ∀ e ∈ E, proper e
  vertices : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V
  unique : ∀ e ∈ E, ∀ e' ∈ E, ∀ pair ∈ edges e, pair ∈ edges e' → e = e'
  dense : V.length^2 ≤ M * E.length
  curve : ∀ j : Atom V X plane D, pop E (doubleZero (zeros X j.1)) ≤ V.length^2 / D^5
  support : ∀ w ∈ P, pop E (fun e => 0 < cost mode (G w) e) ≤ V.length^2 / D^21

variable [IsCharP F 0] {Y : α → XYZ → F} {M D : Nat}

/-- X2, in common integral units. A q-fold extension may multiply all
heights by q; q is not lost because the same scaling occurs on both sides. -/
theorem affine_gain (p : Points V Y P v h G H)
    (di : DispersionInput V Y E P G .complementary M D) (ratio : Quad α → F)
    (he : ∀ e ∈ E, AffineEdge Y e (ratio e)) (N : Nat) (ht : 336*M*N ≤ D) :
    N * mass E (fun e => height P v (ratio e)) ≤ E.length*H :=
  Nat.le_trans (Nat.mul_le_mul_left _ (affine_sum p ratio di.properE di.vertices he))
    (plane_AD p M N di.hD ht di.hn di.nv di.ne di.properE di.vertices di.unique di.dense
      di.curve di.support)

/-- X1+X2 contradiction. The fixed-field specialization bound and the
positive floor on nonconstant ratios are explicit inputs, not consequences
of finite incidence or of a field of characteristic zero alone. -/
theorem affine_exclusion (p : Points V Y P v h G H)
    (di : DispersionInput V Y E P G .complementary M D) (ratio : Quad α → F)
    (he : ∀ e ∈ E, AffineEdge Y e (ratio e)) (C q : Nat) (hq : 0 < q)
    (ht : 336*M*(2*C+1) ≤ D)
    (floorH : ∀ e ∈ E, q ≤ height P v (ratio e))
    (spec : E.length*H ≤ C*(q*E.length + mass E (fun e => height P v (ratio e)))) : False := by
  have hn : 0 < E.length := by
    have hd := di.hD
    have hp' := Nat.pow_pos (n:=2) (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) di.hn)
    have h' := di.dense
    exact Nat.pos_of_ne_zero (by intro hz; rw [hz,Nat.mul_zero] at h'; omega)
  have hA := mass_mono (s:=E) (f:=fun _ => q) floorH
  rw [mass_const,Nat.mul_comm] at hA
  exact affine_arithmetic hn hq hA spec (affine_gain p di ratio he _ ht)

/-- XXII.2 after the finite height transfer. Delete only the marks with
positive total range. Every remaining closed walk, of any length and with
repetitions allowed, has zero order at every tested place. -/
theorem homogeneous_delete (p : Points V Y P v h G H)
    (di : DispersionInput V Y E P G .six M D) (C L : Nat) (hc : 0 < C)
    (ht : 336*M*((L+1)*C) ≤ D)
    (heightTransfer : E.length*H ≤ C*(E.length + totalCost .six P G E)) :
    L*(E.length - (keep E P G).length) ≤ E.length ∧
      ∀ {a : α} {z : F} {t}, Walk Y (keep E P G) a a z t → z ≠ 0 ∧ ∀ w ∈ P, (v w).ord z = 0 := by
  have hl := plane_AD p M ((L+1)*C) di.hD ht di.hn di.nv di.ne di.properE di.vertices
    di.unique di.dense di.curve di.support
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ (keep_loss E P G))
    (fixed_arithmetic hc heightTransfer hl),fun hwalk => kept_cycles p di.properE di.vertices hwalk⟩

end
end CapVal101
#print axioms CapVal101.affine_order
#print axioms CapVal101.affine_gain
#print axioms CapVal101.affine_exclusion
#print axioms CapVal101.walk_bound
#print axioms CapVal101.short_gain
#print axioms CapVal101.homogeneous_delete
