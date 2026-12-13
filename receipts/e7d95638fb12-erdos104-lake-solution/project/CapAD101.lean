import Std

/-!
 #101: the finite arithmetic-dispersion argument, on lists of actual mark pairs.
 All local losses and heights have already been put in a common integral unit.
 Field-theoretic inputs are stated separately, not smuggled in as an averaged bound.
-/
namespace CapAD101
open Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α β ε ω : Type}

def mass (s : List α) (f : α → Nat) : Nat := (s.map f).sum

@[simp] theorem mass_nil (f : α → Nat) : mass [] f = 0 := rfl
@[simp] theorem mass_cons (a : α) (s : List α) (f : α → Nat) :
    mass (a::s) f = f a + mass s f := by simp [mass]
theorem mass_add (s : List α) (f g : α → Nat) :
    mass s (fun x => f x + g x) = mass s f + mass s g := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [mass_cons, ih]; omega

theorem mass_const (s : List α) (c : Nat) : mass s (fun _ => c) = s.length * c := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem mass_mul (s : List α) (c : Nat) (f : α → Nat) :
    mass s (fun x => c * f x) = c * mass s f := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih, Nat.mul_add]
theorem mass_mulR (s : List α) (f : α → Nat) (c : Nat) :
    mass s (fun x => f x * c) = mass s f * c := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih, Nat.add_mul]

theorem mass_mono {s : List α} {f g : α → Nat} (h : ∀ x ∈ s, f x ≤ g x) :
    mass s f ≤ mass s g := by
  induction s with
  | nil => simp
  | cons a s ih =>
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx])) |>
      (by simpa only [mass_cons] using ·)
theorem mass_congr {s : List α} {f g : α → Nat} (h : ∀ x ∈ s, f x = g x) :
    mass s f = mass s g := by unfold mass; rw [List.map_congr_left h]
theorem mass_zero {s : List α} {f : α → Nat} (h : ∀ x ∈ s, f x = 0) :
    mass s f = 0 := by rw [mass_congr (g:=fun _ => 0) h, mass_const, Nat.mul_zero]

theorem mass_comm (s : List α) (t : List β) (f : α → β → Nat) :
    mass s (fun x => mass t (fun y => f x y)) =
    mass t (fun y => mass s (fun x => f x y)) := by
  induction s with
  | nil => simp [mass_const]
  | cons a s ih => simp only [mass_cons, mass_add, ih]

theorem mass_map (s : List α) (f : α → β) (g : β → Nat) :
    mass (s.map f) g = mass s (fun x => g (f x)) := by simp [mass, Function.comp_def]
theorem mass_append (s t : List α) (f : α → Nat) :
    mass (s ++ t) f = mass s f + mass t f := by simp [mass]
theorem mass_flatMap (s : List α) (f : α → List β) (g : β → Nat) :
    mass (s.flatMap f) g = mass s (fun x => mass (f x) g) := by
  induction s with
  | nil => simp
  | cons a s ih => simp [mass_append, ih]

theorem mass_perm {s t : List α} (h : s.Perm t) (f : α → Nat) : mass s f = mass t f := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap a b t => simp only [mass_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem mass_subset {s t : List α} (nd : s.Nodup) (sub : ∀ x ∈ s, x ∈ t)
    (f : α → Nat) : mass s f ≤ mass t f := by
  induction s generalizing t with
  | nil => simp
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp nd
    rw [mass_perm (List.perm_cons_erase (sub a (by simp))), mass_cons, mass_cons]
    apply Nat.add_le_add_left
    apply ih hs
    intro x hx
    have hxa : x ≠ a := by intro h; subst x; exact ha hx
    exact (List.mem_erase_of_ne hxa).mpr (sub x (by simp [hx]))

theorem mass_elem {s : List α} {a : α} (ha : a ∈ s) (f : α → Nat) : f a ≤ mass s f := by
  rw [mass_perm (List.perm_cons_erase ha), mass_cons]
  exact Nat.le_add_right _ _

def tick (P : Prop) : Nat := if P then 1 else 0
@[simp] theorem tick_true {P : Prop} (h : P) : tick P = 1 := by simp [tick, h]
@[simp] theorem tick_false {P : Prop} (h : ¬P) : tick P = 0 := by simp [tick, h]

def draws (s : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => s.flatMap (fun a => (draws s k).map (fun t => a::t))

theorem draw_sum (s : List α) (k : Nat) (f : List α → Nat) :
    mass (draws s (k+1)) f = mass s (fun a => mass (draws s k) (fun t => f (a::t))) := by
  simp only [draws, mass_flatMap, mass_map]

theorem draw_length (s : List α) (k : Nat) : (draws s k).length = s.length ^ k := by
  induction k with
  | zero => simp [draws]
  | succ k ih =>
    have h := draw_sum s k (fun _ => 1)
    simpa only [mass_const, Nat.mul_one, Nat.one_mul, ih, Nat.pow_succ, Nat.mul_comm] using h

theorem draw_mem {s : List α} {k : Nat} {t : List α} (h : t ∈ draws s k) :
    t.length = k ∧ ∀ a ∈ t, a ∈ s := by
  induction k generalizing t with
  | zero => simp [draws] at h; simp [h]
  | succ k ih =>
    rw [draws, List.mem_flatMap] at h
    obtain ⟨a,ha,hm⟩ := h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    obtain ⟨h₁,h₂⟩ := ih hu
    simpa [h₁, ha] using h₂

/-- Slot exchange under fully independent draws *with* replacement. -/
theorem exchange (s : List α) (k : Nat) (F : List α → α → Nat)
    (sym : ∀ {t u}, List.Perm t u → ∀ a, F t a = F u a) :
    mass (draws s (k+1)) (fun t => mass t (F t)) =
    (k+1) * mass s (fun a => mass (draws s k) (fun t => F (a::t) a)) := by
  induction k generalizing F with
  | zero => rw [draw_sum]; simp [draws]
  | succ k ih =>
    rw [draw_sum]
    simp only [mass_cons, mass_add]
    let A := mass s (fun a => mass (draws s (k+1)) (fun t => F (a::t) a))
    have h : mass s (fun x => mass (draws s (k+1)) (fun t => mass t (F (x::t)))) =
        (k+1) * A := by
      calc
        _ = mass s (fun x => (k+1) * mass s (fun a =>
               mass (draws s k) (fun t => F (x::a::t) a))) := by
            apply mass_congr
            intro x _
            exact ih (fun t => F (x::t)) (fun hp => sym (hp.cons x))
        _ = (k+1) * A := by
            rw [mass_mul, mass_comm]
            apply congrArg ((k+1) * ·)
            apply mass_congr
            intro a _
            rw [draw_sum]
            apply mass_congr
            intro x _
            exact mass_congr fun t _ => sym (List.Perm.swap a x t) a
    rw [h]
    change A + (k+1)*A = (k+1+1)*A
    rw [Nat.succ_mul (k+1), Nat.add_comm]

/-- Exchange ordered pairs of distinct slots; repeated vertices contribute zero on the diagonal. -/
theorem exchange₂ (s : List α) (k : Nat) (F : List α → α → α → Nat)
    (sym : ∀ {t u}, List.Perm t u → ∀ a b, F t a b = F u a b)
    (diag : ∀ t a, F t a a = 0) :
    mass (draws s (k+2)) (fun t => mass t (fun a => mass t (F t a))) =
      (k+2) * ((k+1) * mass s (fun a => mass s (fun b =>
        mass (draws s k) (fun t => F (a::b::t) a b)))) := by
  rw [exchange s (k+1) (fun t a => mass t (F t a)) (by
    intro t u h a
    rw [mass_perm h]
    exact mass_congr fun b _ => sym h a b)]
  simp only [mass_cons, diag, Nat.zero_add]
  rw [← mass_mul s (k+1)]
  apply congrArg ((k+2) * ·)
  apply mass_congr
  intro a _
  exact exchange s k (fun t => F (a::t) a) (fun h => sym (h.cons a) a)

/-- A one-step bound, unioned over positions without any probabilistic axioms. -/
theorem draw_bad (s : List α) (k q : Nat) (P : List α → Prop) (h₀ : P [])
    (hstep : ∀ t, t.length < k → P t → mass s (fun a => tick (¬P (a::t))) ≤ q) :
    s.length * mass (draws s k) (fun t => tick (¬P t)) ≤ k * q * s.length ^ k := by
  induction k with
  | zero => simp [draws, h₀]
  | succ k ih =>
    have hi := ih fun t h => hstep t (Nat.lt_succ_of_lt h)
    rw [draw_sum, mass_comm, Nat.pow_succ]
    have hle : mass (draws s k) (fun t => mass s (fun a => tick (¬P (a::t)))) ≤
        mass (draws s k) (fun t => q + s.length * tick (¬P t)) := by
      apply mass_mono
      intro t ht
      by_cases hp : P t
      · simpa [hp] using hstep t (by rw [(draw_mem ht).1]; omega) hp
      · simp only [tick_true hp, Nat.mul_one]
        apply Nat.le_trans (m:=mass s (fun _ => 1))
        · apply mass_mono
          intro x _
          simp only [tick]; split <;> omega
        · simp [mass_const]
    rw [mass_add, mass_const, draw_length, mass_mul] at hle
    have h' := Nat.mul_le_mul_left s.length (Nat.le_trans hle
        (Nat.add_le_add_left hi (s.length ^ k * q)))
    apply Nat.le_trans h'
    exact Nat.le_of_eq (by grind)

theorem draw_half (s : List α) (k q : Nat) (P : List α → Prop) (h₀ : P [])
    (hstep : ∀ t, t.length < k → P t → mass s (fun a => tick (¬P (a::t))) ≤ q)
    (hs : 0 < s.length) (hsmall : 2*k*q ≤ s.length) :
    s.length ^ k ≤ 2 * mass (draws s k) (fun t => tick (P t)) := by
  have h := draw_bad s k q P h₀ hstep
  let A := mass (draws s k) (fun t => tick (¬P t))
  let B := mass (draws s k) (fun t => tick (P t))
  have hsum : A + B = s.length ^ k := by
    unfold A B
    rw [← mass_add, mass_congr (g:=fun _ => 1) (by
      intro t _
      by_cases hp : P t <;> simp [hp]), mass_const, draw_length, Nat.mul_one]
  have h₂ : 2*A ≤ s.length ^ k := by
    apply Nat.le_of_mul_le_mul_left _ hs
    calc
      _ = 2 * (s.length * A) := by ac_rfl
      _ ≤ 2 * (k * q * s.length ^ k) := Nat.mul_le_mul_left _ h
      _ = (2*k*q)*s.length^k := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hsmall
  change _ ≤ 2*B
  omega

/-- Diagonal entries are artificial zeroes; only distinct-endpoint triangles are needed. -/
structure Close (V : List α) (g : α → α → Nat) : Prop where
  sym : ∀ a ∈ V, ∀ b ∈ V, g a b = g b a
  diag : ∀ a ∈ V, g a a = 0
  ultra : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ c → ∀ t, t ≤ g b a → t ≤ g b c → t ≤ g a c

def near (V : List α) (g : α → α → Nat) (a : α) (t : Nat) : Nat :=
  mass V (fun x => tick (t ≤ g a x))

def Light (V : List α) (g : α → α → Nat) (L : Nat) (a b : α) : Prop :=
  a ≠ b ∧ 0 < g a b ∧ near V g a (g a b) ≤ L ∧ near V g b (g a b) ≤ L

def lg (V : List α) (g : α → α → Nat) (L : Nat) (a b : α) : Nat :=
  if Light V g L a b then g a b else 0

def Iso (g : α → α → Nat) (t : List α) (a b : α) : Prop :=
  ∀ u ∈ t, u ≠ a → u ≠ b → g a u < g a b ∧ g b u < g a b

variable {V S : List α} {g : α → α → Nat} {L k q H D : Nat}
  {ind : List α → Prop}

theorem light_swap {a b : α} (hc : Close V g) (ha : a ∈ V) (hb : b ∈ V)
    (hp : Light V g L a b) : Light V g L b a := by
  unfold Light
  rw [hc.sym b hb a ha]
  exact ⟨Ne.symm hp.1, hp.2.1, hp.2.2.2, hp.2.2.1⟩

theorem iso_swap {a b : α} {t : List α} (hc : Close V g) (ha : a ∈ V) (hb : b ∈ V)
    (h : Iso g t a b) : Iso g t b a := by
  intro u hu hua hub
  rw [hc.sym b hb a ha]
  exact (h u hu hub hua).symm

theorem iso_unique {a b c : α} {t : List α} (hb : b ∈ t) (hc : c ∈ t)
    (hab : a ≠ b) (hac : a ≠ c) (h₁ : Iso g t a b) (h₂ : Iso g t a c) : b = c := by
  apply Classical.byContradiction
  intro h
  exact Nat.lt_asymm (h₁ c hc hac.symm (Ne.symm h)).1 (h₂ b hb hab.symm h).1

theorem min_witness {s : List α} (f : α → Nat) (P : α → Prop)
    (h : ∃ x ∈ s, P x) : ∃ x ∈ s, P x ∧ ∀ y ∈ s, P y → f x ≤ f y := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    by_cases hs : ∃ x ∈ s, P x
    · obtain ⟨x,hx,hpx,hm⟩ := ih hs
      by_cases hp : P a ∧ f a < f x
      · refine ⟨a, by simp, hp.1, ?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · exact Nat.le_trans (Nat.le_of_lt hp.2) (hm y hy py)
      · refine ⟨x, by simp [hx], hpx, ?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_of_not_lt fun hlt => hp ⟨py,hlt⟩
        · exact hm y hy py
    · obtain ⟨x,hx,hpx⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨x, by simp, hpx, ?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · exact False.elim (hs ⟨y,hy,py⟩)
      · exact False.elim (hs ⟨x,hx,hpx⟩)

theorem light_count (V : List α) (g : α → α → Nat) (L : Nat) (a : α) :
    mass V (fun x => tick (Light V g L a x)) ≤ L := by
  by_cases h : ∃ x ∈ V, Light V g L a x
  · obtain ⟨b, _, hb, hm⟩ := min_witness (g a) (Light V g L a) h
    apply Nat.le_trans _ hb.2.2.1
    apply mass_mono
    intro x hx
    by_cases h' : Light V g L a x
    · simp [h', hm x hx h']
    · simp [h']
  · rw [mass_zero (by
      intro x hx
      exact tick_false fun h' => h ⟨x,hx,h'⟩)]
    exact Nat.zero_le _

def allG (V : List α) (g : α → α → Nat) := mass V (fun x => mass V (g x))

theorem unique_count {s : List α} (hs : s.Nodup) (a : α) :
    mass s (fun z => tick (z = a)) ≤ 1 := by
  induction s with
  | nil => simp
  | cons u s ih =>
    obtain ⟨hu,hd⟩ := List.nodup_cons.mp hs
    rw [mass_cons]
    by_cases h : u = a
    · subst a
      rw [mass_zero (by
        intro z hz
        exact tick_false fun e => hu (e ▸ hz))]
      simp
    · simpa [h] using ih hd

/-- A large ball charges the entire off-diagonal clique at the same threshold. -/
theorem heavy_ball (nd : V.Nodup) (hc : Close V g) {a : α} (ha : a ∈ V)
    (t : Nat) (hh : L < near V g a t) : L * (L+1) * t ≤ allG V g := by
  have hrow : ∀ x ∈ V, t ≤ g a x → L*t ≤ mass V (g x) := by
    intro x hx htx
    have h : near V g a t * t ≤ mass V (g x) + 1*t := by
      apply Nat.le_trans (m:=mass V (g x) + mass V (fun z => tick (z=x)) * t) _
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (unique_count nd x)) _)
      unfold near
      rw [← mass_mulR, ← mass_mulR, ← mass_add]
      apply mass_mono
      intro z hz
      by_cases ht : t ≤ g a z
      · by_cases he : z = x
        · simp [he,htx]
        · simpa [ht,he] using hc.ultra x hx a ha z hz (Ne.symm he) t htx ht
      · simp [ht]
    have h' := Nat.le_trans (Nat.mul_le_mul_right t hh) h
    rw [Nat.succ_mul] at h'
    omega
  calc
    _ = (L+1)*(L*t) := by ac_rfl
    _ ≤ near V g a t * (L*t) := Nat.mul_le_mul_right _ hh
    _ ≤ allG V g := by
      unfold near allG
      rw [← mass_mulR]
      apply mass_mono
      intro x hx
      by_cases ht : t ≤ g a x
      · simpa [ht] using hrow x hx ht
      · simp [ht]

theorem local_split (nd : V.Nodup) (hc : Close V g) {a b : α}
    (ha : a ∈ V) (hb : b ∈ V) (L : Nat) :
    L*(L+1)*g a b ≤ L*(L+1)*lg V g L a b + allG V g := by
  by_cases h : Light V g L a b
  · simp [lg, h]
  by_cases h₀ : g a b = 0
  · simp [h₀]
  have hne : a ≠ b := by intro e; subst b; exact h₀ (hc.diag a ha)
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  by_cases hl : near V g a (g a b) ≤ L
  · exact heavy_ball nd hc hb _ (Nat.lt_of_not_ge fun hr =>
      h ⟨hne, Nat.pos_of_ne_zero h₀, hl, hr⟩)
  · exact heavy_ball nd hc ha _ (Nat.lt_of_not_ge hl)

/-- A set of row replacements R_a ← R_a - R_b using pairwise disjoint rows. -/
structure DisjointRows (t : List α) (pick : α → α → Prop) : Prop where
  members : ∀ {a b}, pick a b → a ∈ t ∧ b ∈ t
  source : ∀ {a b c}, pick a b → pick a c → b = c
  target : ∀ {a b c}, pick b a → pick c a → b = c
  separate : ∀ {a b c}, pick a b → pick b c → False

/-- Arithmetic primitives: independence of evaluation rows, one-step spanning
  obstruction, normalized determinant loss and the disjoint-row valuation bound.
  In particular no iid-sampling or total light-pair inequality is assumed. -/
structure RowData (S : List α) (places : List ω) (G : ω → α → α → Nat)
    (k q D H : Nat) where
  key : α → Nat
  keyInj : ∀ a ∈ S, ∀ b ∈ S, key a = key b → a = b
  indep : List α → Prop
  perm : ∀ {u t}, List.Perm u t → (indep u ↔ indep t)
  pair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → indep [a,b]
  extend : ∀ t, (∀ x ∈ t, x ∈ S) → t.length < k+2 → indep t →
     mass S (fun a => tick (¬indep (a::t))) ≤ q
  loss : List α → ω → Nat
  globalLoss : ∀ t, (∀ x ∈ t, x ∈ S) → t.length = k+2 → indep t →
    mass places (loss t) ≤ (k+2)*D*H
  rows : ∀ t, (∀ x ∈ t, x ∈ S) → t.length = k+2 → indep t → ∀ w ∈ places,
    ∀ pick, DisjointRows t pick →
    mass t (fun a => mass t (fun b => if pick a b then G w a b else 0)) ≤ loss t w

def win (V : List α) (g : α → α → Nat) (L : Nat) (ind : List α → Prop)
    (t : List α) (a b : α) := ind t ∧ Light V g L a b ∧ Iso g t a b

def score (V : List α) (g : α → α → Nat) (L : Nat) (ind : List α → Prop)
    (t : List α) (a b : α) : Nat := if win V g L ind t a b then g a b else 0

def oriented (V : List α) (g : α → α → Nat) (L : Nat) (ind : List α → Prop)
    (t : List α) (p : α → α → Prop) (a b : α) :=
  a ∈ t ∧ b ∈ t ∧ win V g L ind t a b ∧ p a b

theorem oriented_ok {t : List α} (sub : ∀ x ∈ t, x ∈ V) (hc : Close V g)
    (p : α → α → Prop) (ha : ∀ a b, p a b → p b a → False) :
    DisjointRows t (oriented V g L ind t p) := by
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · intro a b c h₁ h₂
    exact iso_unique h₁.2.1 h₂.2.1 h₁.2.2.1.2.1.1 h₂.2.2.1.2.1.1
      h₁.2.2.1.2.2 h₂.2.2.1.2.2
  · intro a b c h₁ h₂
    exact iso_unique h₁.1 h₂.1 h₁.2.2.1.2.1.1.symm h₂.2.2.1.2.1.1.symm
      (iso_swap hc (sub _ h₁.1) (sub _ h₁.2.1) h₁.2.2.1.2.2)
      (iso_swap hc (sub _ h₂.1) (sub _ h₂.2.1) h₂.2.2.1.2.2)
  · intro a b c h₁ h₂
    have e := iso_unique h₁.1 h₂.2.1 h₁.2.2.1.2.1.1.symm h₂.2.2.1.2.1.1
      (iso_swap hc (sub _ h₁.1) (sub _ h₁.2.1) h₁.2.2.1.2.2) h₂.2.2.1.2.2
    subst c
    exact ha a b h₁.2.2.2 h₂.2.2.2

variable {places : List ω} {G : ω → α → α → Nat}

theorem score_perm (r : RowData S places G k q D H) (V : List α)
    (g : α → α → Nat) (L : Nat) {u t : List α} (hp : u.Perm t) (a b : α) :
    score V g L r.indep u a b = score V g L r.indep t a b := by
  have hi : Iso g u a b ↔ Iso g t a b := by simp only [Iso, hp.mem_iff]
  by_cases h : win V g L r.indep u a b
  · have h' : win V g L r.indep t a b := ⟨(r.perm hp).mp h.1, h.2.1, hi.mp h.2.2⟩
    simp [score,h,h']
  · have h' : ¬win V g L r.indep t a b := fun hh =>
      h ⟨(r.perm hp).mpr hh.1, hh.2.1, hi.mpr hh.2.2⟩
    simp [score,h,h']

theorem score_diag (V : List α) (g : α → α → Nat) (L : Nat) (ind : List α → Prop)
    (t : List α) (a : α) : score V g L ind t a a = 0 := by simp [score,win,Light]

theorem score_local (r : RowData S places G k q D H)
    (sub : ∀ x ∈ S, x ∈ V) {t : List α} (ht : ∀ x ∈ t, x ∈ S)
    (hl : t.length = k+2) (hi : r.indep t) {w : ω} (hw : w ∈ places)
    (hc : Close V (G w)) (L : Nat) :
    mass t (fun a => mass t (score V (G w) L r.indep t a)) ≤ 2 * r.loss t w := by
  let p := oriented V (G w) L r.indep t (fun a b => r.key a < r.key b)
  let p' := oriented V (G w) L r.indep t (fun a b => r.key b < r.key a)
  have hsub : ∀ x ∈ t, x ∈ V := fun x hx => sub x (ht x hx)
  have hp : DisjointRows t p := oriented_ok hsub hc _ (fun _ _ => Nat.lt_asymm)
  have hp' : DisjointRows t p' := oriented_ok hsub hc _ (fun _ _ => Nat.lt_asymm)
  have hh := Nat.add_le_add (r.rows t ht hl hi w hw p hp) (r.rows t ht hl hi w hw p' hp')
  rw [Nat.two_mul]
  apply Nat.le_trans _ hh
  rw [← mass_add]
  apply mass_mono
  intro a ha
  rw [← mass_add]
  apply mass_mono
  intro b hb
  by_cases hg : win V (G w) L r.indep t a b
  · have hn : r.key a ≠ r.key b := fun h => hg.2.1.1 (r.keyInj a (ht _ ha) b (ht _ hb) h)
    rcases Nat.lt_or_gt_of_ne hn with h | h
    · have h' : p a b := ⟨ha,hb,hg,h⟩
      simp [score,hg,h']
    · have h' : p' a b := ⟨ha,hb,hg,h⟩
      simp [score,hg,h']
  · simp [score,hg]

theorem score_global (r : RowData S places G k q D H)
    (sub : ∀ x ∈ S, x ∈ V) (hc : ∀ w ∈ places, Close V (G w))
    {t : List α} (ht : t ∈ draws S (k+2)) (L : Nat) :
    mass places (fun w => mass t (fun a => mass t (score V (G w) L r.indep t a)))
       ≤ 2 * ((k+2)*D*H) := by
  obtain ⟨hl,ht'⟩ := draw_mem ht
  by_cases hi : r.indep t
  · apply Nat.le_trans _ (Nat.mul_le_mul_left 2 (r.globalLoss t ht' hl hi))
    rw [← mass_mul]
    exact mass_mono fun w hw => score_local r sub ht' hl hi hw (hc w hw) L
  · suffices mass places (fun w => mass t (fun a => mass t (score V (G w) L r.indep t a))) = 0 by
      rw [this]; exact Nat.zero_le _
    apply mass_zero
    intro w _
    apply mass_zero
    intro a _
    apply mass_zero
    intro b _
    simp [score,win,hi]

def safe (S : List α) (ind : List α → Prop) (g : α → α → Nat)
    (a b : α) (t : List α) :=
  (∀ x ∈ t, x ∈ S) ∧ ind (a::b::t) ∧ Iso g (a::b::t) a b

theorem safe_initial (r : RowData S places G k q D H) {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hn : a ≠ b) (g : α → α → Nat) :
    safe S r.indep g a b [] := by
  refine ⟨by simp, r.pair a ha b hb hn, ?_⟩
  intro x hx hxa hxb
  simp [hxa,hxb] at hx

theorem safe_step (r : RowData S places G k q D H) (nd : S.Nodup)
    (sub : ∀ x ∈ S, x ∈ V) {a b : α} (ha : a ∈ S) (hb : b ∈ S)
    (hp : Light V g L a b) {t : List α} (hl : t.length < k)
    (ht : safe S r.indep g a b t) :
    mass S (fun x => tick (¬safe S r.indep g a b (x::t))) ≤ q + 2*L := by
  let I := fun x => tick (¬r.indep (x::a::b::t))
  let A := fun x => tick (g a b ≤ g a x)
  let B := fun x => tick (g a b ≤ g b x)
  have hi : mass S I ≤ q := by
    apply r.extend (a::b::t) _ _ ht.2.1
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · exact ha
      · exact hb
      · exact ht.1 _ hy
    · simp [hl]
  have hA := Nat.le_trans (mass_subset nd sub A) hp.2.2.1
  have hB := Nat.le_trans (mass_subset nd sub B) hp.2.2.2
  rw [Nat.two_mul]
  apply Nat.le_trans _ (Nat.add_le_add hi (Nat.add_le_add hA hB))
  rw [← mass_add, ← mass_add]
  apply mass_mono
  intro x hx
  have hon : r.indep (x::a::b::t) → g a x < g a b → g b x < g a b →
      safe S r.indep g a b (x::t) := by
    intro hix hax hbx
    refine ⟨?_,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact ht.1 y hy
    · exact (r.perm ((List.Perm.swap a x (b::t)).trans ((List.Perm.swap b x t).cons a))).mp hix
    · intro y hy hya hyb
      simp only [List.mem_cons] at hy
      rcases hy with e | e | rfl | hy
      · exact False.elim (hya e)
      · exact False.elim (hyb e)
      · exact ⟨hax,hbx⟩
      · exact ht.2.2 y (by simp [hy]) hya hyb
  unfold I A B tick
  split
  · rename_i hf
    split
    · omega
    · rename_i hix
      have hix' := Classical.byContradiction hix
      split
      · omega
      · split
        · omega
        · exact False.elim (hf (hon hix' (by omega) (by omega)))
  · exact Nat.zero_le _

theorem pair_gain (r : RowData S places G k q D H) (nd : S.Nodup)
    (sub : ∀ x ∈ S, x ∈ V) (hs : 0 < S.length)
    (hsmall : 2*k*(q+2*L) ≤ S.length)
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) (g : α → α → Nat) :
    S.length ^ k * lg V g L a b ≤
      2 * mass (draws S k) (fun t => score V g L r.indep (a::b::t) a b) := by
  by_cases hp : Light V g L a b
  · have h := draw_half S k (q+2*L) (safe S r.indep g a b)
        (safe_initial r ha hb hp.1 g) (fun _ => safe_step r nd sub ha hb hp) hs hsmall
    simp only [lg, if_pos hp]
    apply Nat.le_trans (Nat.mul_le_mul_right (g a b) h)
    rw [Nat.mul_assoc, ← mass_mulR]
    apply Nat.mul_le_mul_left
    apply mass_mono
    intro t _
    by_cases ht : safe S r.indep g a b t
    · have hw : win V g L r.indep (a::b::t) a b := ⟨ht.2.1,hp,ht.2.2⟩
      simp [ht,score,hw]
    · simp [ht]
  · simp [lg,hp]

def residual (S V : List α) (places : List ω) (G : ω → α → α → Nat) (L : Nat) :=
  mass places (fun w => mass S (fun a => mass S (lg V (G w) L a)))

theorem pair_sum (r : RowData S places G k q D H) (nd : S.Nodup)
    (sub : ∀ x ∈ S, x ∈ V) (hs : 0 < S.length) (hsmall : 2*k*(q+2*L) ≤ S.length)
    (g : α → α → Nat) :
    (k+2)*((k+1)*(S.length^k * mass S (fun a => mass S (lg V g L a)))) ≤
    2 * mass (draws S (k+2)) (fun t => mass t (fun a => mass t (score V g L r.indep t a))) := by
  rw [exchange₂ S k (score V g L r.indep) (score_perm r V g L) (score_diag V g L r.indep)]
  rw [Nat.mul_left_comm 2 (k+2), Nat.mul_left_comm 2 (k+1)]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  rw [← mass_mul, ← mass_mul S 2]
  apply mass_mono
  intro a ha
  rw [← mass_mul, ← mass_mul S 2]
  exact mass_mono fun b hb => pair_gain r nd sub hs hsmall ha hb g

/-- The determinant sample estimate, with the full (m-1) gain, m=k+2. -/
theorem determinant_gain (r : RowData S places G k q D H) (nd : S.Nodup)
    (sub : ∀ x ∈ S, x ∈ V) (hc : ∀ w ∈ places, Close V (G w))
    (hs : 0 < S.length) (hsmall : 2*k*(q+2*L) ≤ S.length) :
    (k+1)*residual S V places G L ≤ 4*S.length^2*D*H := by
  have h := mass_mono (s:=places) (fun w _ => pair_sum r nd sub hs hsmall (G w))
  simp only [mass_mul] at h
  rw [mass_comm places (draws S (k+2))] at h
  have hu := mass_mono (s:=draws S (k+2)) (fun _ ht => score_global r sub hc ht L)
  rw [mass_const, draw_length] at hu
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < k+2 by omega) (Nat.pow_pos (n:=k) hs))
  calc
    _ = (k+2)*((k+1)*(S.length^k*residual S V places G L)) := by ac_rfl
    _ ≤ _ := h
    _ ≤ _ := Nat.mul_le_mul_left 2 hu
    _ = _ := by rw [Nat.pow_add]; grind

/-- Four distinct labels on a retained mark. No choices of preferred pair are required. -/
structure Quad (α : Type) where
  a : α
  b : α
  c : α
  d : α

def edges (e : Quad α) : List (α × α) :=
  [(e.a,e.b),(e.c,e.d),(e.a,e.c),(e.b,e.d),(e.a,e.d),(e.b,e.c)]

def R (g : α → α → Nat) (e : Quad α) : Nat :=
  let u := g e.a e.b
  let v := g e.c e.d
  let x := g e.a e.c
  let y := g e.b e.d
  let z := g e.a e.d
  let t := g e.b e.c
  max (max u v) (max (max x y) (max z t)) - min (min u v) (min (min x y) (min z t))

def Q (g : α → α → Nat) (e : Quad α) : Nat :=
  let u := g e.a e.b + g e.c e.d
  let v := g e.a e.c + g e.b e.d
  let x := g e.a e.d + g e.b e.c
  max u (max v x) - min u (min v x)

inductive Mode where
  | six
  | complementary

def cost (mode : Mode) (g : α → α → Nat) (e : Quad α) : Nat :=
  match mode with
  | .six => R g e
  | .complementary => Q g e

theorem cost_bound (mode : Mode) (g : α → α → Nat) (e : Quad α) :
    cost mode g e ≤ mass (edges e) (fun p => g p.1 p.2) := by
  cases mode <;> simp only [cost,R,Q,edges,mass_cons,mass_nil] <;> omega

def doubleZero (z : α → Prop) (e : Quad α) := ∃ p ∈ edges e, z p.1 ∧ z p.2

def discarded (J : List β) (Z : β → α → Prop) (e : Quad α) :=
  ∃ j ∈ J, doubleZero (Z j) e

variable {E : List (Quad α)} {J : List β} {Z : β → α → Prop}
  {A : β → ω → α → Nat} {U B : Nat} {mode : Mode}

structure ADData (V S : List α) (E : List (Quad α)) (places : List ω)
    (G : ω → α → α → Nat) (J : List β) (Z : β → α → Prop)
    (A : β → ω → α → Nat) (mode : Mode) (k D H U B : Nat) : Prop where
  nd : V.Nodup
  survivors : S.Nodup
  sub : ∀ x ∈ S, x ∈ V
  cover : ∀ x ∈ V, x ∈ S ∨ ∃ j ∈ J, Z j x
  endpoints : ∀ e ∈ E, ∀ p ∈ edges e, p.1 ∈ V ∧ p.2 ∈ V
  linear : (E.flatMap edges).Nodup
  close : ∀ w ∈ places, Close V (G w)
  pairHeight : ∀ a ∈ V, ∀ b ∈ V, mass places (fun w => G w a b) ≤ 2*H
  evaluation : ∀ j ∈ J, ∀ w ∈ places, ∀ a ∈ V, ∀ b ∈ V,
    Z j a → ¬Z j b → G w a b ≤ A j w b
  evalHeight : ∀ j ∈ J, ∀ b ∈ V, mass places (fun w => A j w b) ≤ (k+2+1)*D*H
  curve : ∀ j ∈ J, mass E (fun e => tick (doubleZero (Z j) e)) ≤ U
  support : ∀ w ∈ places, mass E (fun e => tick (0 < cost mode (G w) e)) ≤ B

theorem height_sum {s : List α} (h : ∀ a ∈ s, ∀ b ∈ s, mass places (fun w => G w a b) ≤ 2*H) :
    mass places (fun w => allG s (G w)) ≤ s.length^2 * (2*H) := by
  unfold allG
  rw [mass_comm, Nat.pow_two, Nat.mul_assoc, ← mass_const s (s.length * (2*H))]
  apply mass_mono
  intro a ha
  rw [mass_comm, ← mass_const]
  exact mass_mono fun b hb => h a ha b hb

theorem cost_height (d : ADData V S E places G J Z A mode k D H U B) {e : Quad α}
    (he : e ∈ E) : mass places (fun w => cost mode (G w) e) ≤ 12*H := by
  apply Nat.le_trans (mass_mono (fun w _ => cost_bound mode (G w) e))
  rw [mass_comm]
  apply Nat.le_trans (m:=mass (edges e) (fun _ => 2*H))
  · apply mass_mono
    intro p hp
    obtain ⟨ha,hb⟩ := d.endpoints e he p hp
    exact d.pairHeight _ ha _ hb
  · rw [mass_const]
    change 6*(2*H) ≤ 12*H
    omega

theorem discard_count (d : ADData V S E places G J Z A mode k D H U B) :
    mass E (fun e => tick (discarded J Z e)) ≤ J.length * U := by
  rw [← mass_const]
  have h := mass_mono (s:=J) d.curve
  rw [mass_comm] at h
  apply Nat.le_trans _ h
  apply mass_mono
  intro e _
  by_cases he : discarded J Z e
  · rw [tick_true he]
    obtain ⟨j,hj,hd⟩ := he
    simpa [hd] using mass_elem hj (fun i => tick (doubleZero (Z i) e))
  · simp [he]

theorem discard_loss (d : ADData V S E places G J Z A mode k D H U B) :
    mass places (fun w => mass E (fun e =>
      tick (discarded J Z e) * cost mode (G w) e)) ≤ J.length * U * (12*H) := by
  rw [mass_comm]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (discard_count d))
  rw [← mass_mulR]
  apply mass_mono
  intro e he
  rw [mass_mul]
  exact Nat.mul_le_mul_left _ (cost_height d he)

theorem residual_small (d : ADData V S E places G J Z A mode k D H U B) (L : Nat) :
    residual S V places G L ≤ S.length^2 * (2*H) := by
  have h := height_sum (s:=S) (G:=G) (places:=places) (H:=H)
      (fun a ha b hb => d.pairHeight a (d.sub a ha) b (d.sub b hb))
  apply Nat.le_trans _ h
  apply mass_mono
  intro w _
  apply mass_mono
  intro a _
  apply mass_mono
  intro b _
  unfold lg
  split <;> omega

theorem length_sub {s t : List α} (nd : s.Nodup) (sub : ∀ x ∈ s, x ∈ t) :
    s.length ≤ t.length := by simpa [mass_const] using mass_subset nd sub (fun _ => 1)

theorem residual_bound (d : ADData V S E places G J Z A mode k D H U B)
    (r : RowData S places G k q D H) (L : Nat) :
    (k+1)*residual S V places G L ≤
      4*V.length^2*D*H + (k+1)*(2*k*(q+2*L))^2*(2*H) := by
  by_cases h : S.length ≤ 2*k*(q+2*L)
  · apply Nat.le_trans _ (Nat.le_add_left _ _)
    rw [Nat.mul_assoc (k+1)]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans (residual_small d L)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
  · apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Nat.le_trans (determinant_gain r d.survivors d.sub d.close (by omega) (by omega))
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (length_sub d.survivors d.sub) 2)))

def extra (J : List β) (A : β → ω → α → Nat) (w : ω) (x : α) : Nat :=
  mass J (fun j => A j w x)

def live (S V : List α) (g : α → α → Nat) (L : Nat) (a b : α) : Nat :=
  if a ∈ S ∧ b ∈ S then lg V g L a b else 0

def debit (V : List α) (g : α → α → Nat) (L : Nat) (f : α → Nat) (a b : α) : Nat :=
  tick (Light V g L a b) * f a

def pay (S V : List α) (g : α → α → Nat) (L : Nat) (f : α → Nat) (a b : α) : Nat :=
  live S V g L a b + (debit V g L f a b + debit V g L f b a)

theorem mixed_pair (d : ADData V S E places G J Z A mode k D H U B)
    {w : ω} (hw : w ∈ places) {a b : α} (ha : a ∈ V) (hb : b ∈ V)
    (hs : a ∉ S) (hsep : ∀ j ∈ J, Z j a → ¬ Z j b) :
    G w a b ≤ extra J A w b := by
  obtain ha' | ⟨j,hj,hz⟩ := d.cover a ha
  · exact False.elim (hs ha')
  · exact Nat.le_trans (d.evaluation j hj w hw a ha b hb hz (hsep j hj hz))
      (mass_elem hj (fun i => A i w b))

theorem light_pay (d : ADData V S E places G J Z A mode k D H U B)
    {w : ω} (hw : w ∈ places) {e : Quad α} (he : e ∈ E)
    (hkeep : ¬discarded J Z e) {p : α × α} (hp : p ∈ edges e) (L : Nat) :
    lg V (G w) L p.1 p.2 ≤ pay S V (G w) L (extra J A w) p.1 p.2 := by
  obtain ⟨ha,hb⟩ := d.endpoints e he p hp
  by_cases h : Light V (G w) L p.1 p.2
  · have h' := light_swap (d.close w hw) ha hb h
    unfold pay
    by_cases h₁ : p.1 ∈ S
    · by_cases h₂ : p.2 ∈ S
      · simp [live,h₁,h₂]
      · have hpay := mixed_pair d hw hb ha h₂ (fun j hj hz hz' =>
          hkeep ⟨j,hj,p,hp,hz',hz⟩)
        rw [(d.close w hw).sym p.2 hb p.1 ha] at hpay
        simp only [lg, if_pos h, debit, tick_true h, Nat.one_mul]
        omega
    · have hpay := mixed_pair d hw ha hb h₁ (fun j hj hz hz' =>
        hkeep ⟨j,hj,p,hp,hz,hz'⟩)
      simp only [lg, if_pos h, debit, tick_true h', Nat.one_mul]
      omega
  · simp [lg,h]

theorem active_sum {s t : List α} (nd : t.Nodup) (f : α → Nat) :
    mass t (fun x => if x ∈ s then f x else 0) ≤ mass s f := by
  let a := t.filter (fun x => decide (x ∈ s))
  have ha : a.Nodup := nd.sublist (List.filter_sublist)
  have hmem : ∀ x ∈ a, x ∈ s := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hmass : ∀ u : List α, mass u (fun x => if x ∈ s then f x else 0) =
      mass (u.filter (fun x => decide (x ∈ s))) f := by
    intro u
    induction u with
    | nil => simp
    | cons x u ih =>
      by_cases h : x ∈ s <;> simp [h,ih]
  rw [hmass t]
  exact mass_subset ha hmem f

theorem live_sum (nd : V.Nodup) (S : List α) (g : α → α → Nat) (L : Nat) :
    mass V (fun a => mass V (live S V g L a)) ≤ mass S (fun a => mass S (lg V g L a)) := by
  apply Nat.le_trans _ (active_sum nd (s:=S) (fun a => mass S (lg V g L a)))
  apply mass_mono
  intro a _
  by_cases ha : a ∈ S
  · rw [if_pos ha]
    apply Nat.le_trans _ (active_sum nd (s:=S) (lg V g L a))
    apply mass_mono
    intro b _
    by_cases hb : b ∈ S <;> simp [live,ha,hb]
  · rw [mass_zero (by intro b _; simp [live,ha])]
    exact Nat.zero_le _

theorem debit_sum (V : List α) (g : α → α → Nat) (L : Nat) (f : α → Nat) :
    mass V (fun a => mass V (debit V g L f a)) ≤ L * mass V f := by
  rw [← mass_mul]
  apply mass_mono
  intro a _
  unfold debit
  rw [mass_mulR]
  exact Nat.mul_le_mul_right _ (light_count V g L a)

theorem pay_sum (nd : V.Nodup) (S : List α) (g : α → α → Nat) (L : Nat) (f : α → Nat) :
    mass V (fun a => mass V (pay S V g L f a)) ≤
      mass S (fun a => mass S (lg V g L a)) + 2*L*mass V f := by
  change mass V (fun a => mass V (fun b => pay S V g L f a b)) ≤ _
  simp only [pay, mass_add]
  apply Nat.add_le_add (live_sum nd S g L)
  rw [mass_comm V V (debit V g L f), Nat.mul_assoc, Nat.two_mul]
  have h := debit_sum V g L f
  rw [mass_comm] at h
  exact Nat.add_le_add h h

theorem extra_sum (d : ADData V S E places G J Z A mode k D H U B) :
    mass places (fun w => mass V (extra J A w)) ≤ V.length * J.length * ((k+2+1)*D*H) := by
  rw [mass_comm, Nat.mul_assoc, ← mass_const V]
  apply mass_mono
  intro b hb
  unfold extra
  rw [mass_comm, ← mass_const]
  exact mass_mono fun j hj => d.evalHeight j hj b hb

def cart (s t : List α) := s.flatMap (fun a => t.map (fun b => (a,b)))

theorem shadow_sum (d : ADData V S E places G J Z A mode k D H U B) (f : α → α → Nat) :
    mass E (fun e => mass (edges e) (fun p => f p.1 p.2)) ≤
    mass V (fun a => mass V (f a)) := by
  have hmem : ∀ p ∈ E.flatMap edges, p ∈ cart V V := by
    intro p hp
    obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨ha,hb⟩ := d.endpoints e he p hp
    exact List.mem_flatMap.mpr ⟨p.1,ha,List.mem_map.mpr ⟨p.2,hb,rfl⟩⟩
  have h := mass_subset d.linear hmem (fun p => f p.1 p.2)
  simp only [cart,mass_flatMap,mass_map] at h
  exact h

theorem shadow_pay (d : ADData V S E places G J Z A mode k D H U B) (L : Nat) :
    mass places (fun w => mass E (fun e => mass (edges e) (fun p =>
      pay S V (G w) L (extra J A w) p.1 p.2))) ≤
    residual S V places G L + 2*L*(V.length * J.length * ((k+2+1)*D*H)) := by
  have h := mass_mono (s:=places) (fun w _ =>
    Nat.le_trans (shadow_sum d (pay S V (G w) L (extra J A w)))
      (pay_sum d.nd S (G w) L (extra J A w)))
  rw [mass_add,mass_mul] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ (extra_sum d)) _)

/-- Per-mark split: only marks with nonzero cost pay the heavy-cluster term. -/
theorem pay_mark (d : ADData V S E places G J Z A mode k D H U B)
    {w : ω} (hw : w ∈ places) {e : Quad α} (he : e ∈ E) (L : Nat) :
    L*(L+1) * cost mode (G w) e ≤
      L*(L+1) * (tick (discarded J Z e) * cost mode (G w) e) +
      tick (0 < cost mode (G w) e) * (6 * allG V (G w)) +
      L*(L+1) * mass (edges e) (fun p => pay S V (G w) L (extra J A w) p.1 p.2) := by
  by_cases hbad : discarded J Z e
  · rw [tick_true hbad,Nat.one_mul]
    omega
  by_cases hpos : 0 < cost mode (G w) e
  · rw [tick_false hbad,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,tick_true hpos,Nat.one_mul,
        Nat.add_comm (6 * allG V (G w))]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (cost_bound mode (G w) e))
    have h : 6 * allG V (G w) = mass (edges e) (fun _ => allG V (G w)) := by
      rw [mass_const]; rfl
    rw [h, ← mass_mul, ← mass_mul, ← mass_add]
    apply mass_mono
    intro p hp
    obtain ⟨ha,hb⟩ := d.endpoints e he p hp
    exact Nat.le_trans (local_split d.nd (d.close w hw) ha hb L)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (light_pay d hw he hbad hp L)) _)
  · have hz : cost mode (G w) e = 0 := by omega
    simp [hz]

theorem heavy_total (d : ADData V S E places G J Z A mode k D H U B) :
    mass places (fun w => mass E (fun e =>
      tick (0 < cost mode (G w) e) * (6 * allG V (G w)))) ≤
      B * (6 * (V.length^2 * (2*H))) := by
  have hh := height_sum d.pairHeight
  apply Nat.le_trans _ (Nat.mul_le_mul_left B (Nat.mul_le_mul_left 6 hh))
  rw [← mass_mul, ← mass_mul]
  apply mass_mono
  intro w hw
  rw [mass_mulR]
  exact Nat.mul_le_mul_right _ (d.support w hw)

def totalCost (mode : Mode) (places : List ω) (G : ω → α → α → Nat) (E : List (Quad α)) :=
  mass places (fun w => mass E (fun e => cost mode (G w) e))

theorem total_split (d : ADData V S E places G J Z A mode k D H U B) (L : Nat) :
    L*(L+1)*totalCost mode places G E ≤
    L*(L+1)*(J.length * U * (12*H)) + B*(6*(V.length^2*(2*H))) +
    L*(L+1)*(residual S V places G L + 2*L*(V.length*J.length*((k+2+1)*D*H))) := by
  have h := mass_mono (s:=places) (fun _ hw =>
    mass_mono (s:=E) (fun _ he => pay_mark d hw he L))
  simp only [mass_add, mass_mul] at h
  exact Nat.le_trans h (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ (discard_loss d)) (heavy_total d))
    (Nat.mul_le_mul_left _ (shadow_pay d L)))

/-- Finite arithmetic dispersion for either actual six-distance range R or
complementary range Q. Put n=|V|, J=number of removed irreducible curves,
m=k+2 and K=L(L+1). The first two terms are the rare bad marks and
supported heavy pairs, the third pays projected polynomial evaluations,
and the last two cover large and small residual sets, respectively.
All constants are explicit, and no error term survives H=0. -/
theorem finite_AD (d : ADData V S E places G J Z A mode k D H U B)
    (r : RowData S places G k q D H) (L : Nat) :
    (k+1) * (L*(L+1)) * totalCost mode places G E ≤
      ((k+1) * (12*(L*(L+1))*J.length*U + 12*B*V.length^2 +
         2*(L*(L+1))*L*V.length*J.length*(k+2+1)*D) +
        (L*(L+1)) * (4 * V.length^2 * D + 2*(k+1)*(2*k*(q+2*L))^2)) * H := by
  have hs := total_split d L
  have hr := residual_bound d r L
  let K := L*(L+1)
  let a := K*(J.length * U * (12*H)) + B*(6*(V.length^2*(2*H)))
  let b := 2*L*(V.length*J.length*((k+2+1)*D*H))
  calc
    _ = (k+1)*(K*totalCost mode places G E) := by rw [Nat.mul_assoc]
    _ ≤ (k+1)*(a + K*(residual S V places G L + b)) := Nat.mul_le_mul_left _ hs
    _ = (k+1)*(a+K*b) + K*((k+1)*residual S V places G L) := by grind
    _ ≤ (k+1)*(a+K*b) + K*(4*V.length^2*D*H + (k+1)*(2*k*(q+2*L))^2*(2*H)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _
    _ = _ := by unfold a b K; grind


end
end CapAD101
#print axioms CapAD101.finite_AD
#print axioms CapAD101.determinant_gain
#print axioms CapAD101.local_split
#print axioms CapAD101.pay_mark

