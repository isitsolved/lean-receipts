import CapRoles101

/-!
# Finite insertion counting for the geometric chamber argument

Uniform ordered draws with replacement are used so that no binomial
coefficients, probability-space structure or general-position assumptions
enter the averaging proof. The geometric input is an at-most-four-line
certificate for the chamber, not an estimate on its number of conflicts.
-/

namespace CapChamber101

variable {V M C : Type}

def tot {A : Type} (l : List A) (f : A → Nat) : Nat := (l.map f).sum

private theorem tot_cons {A : Type} (x : A) (l : List A) (f : A → Nat) :
    tot (x::l) f = f x + tot l f := by simp [tot]

private theorem tot_mono {A : Type} {l : List A} {f g : A → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : tot l f ≤ tot l g := by
  induction l with
  | nil => simp [tot]
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    rw [tot_cons,tot_cons]
    exact Nat.add_le_add h.1 (ih h.2)

private theorem tot_add {A : Type} (l : List A) (f g : A → Nat) :
    tot l (fun a => f a + g a) = tot l f + tot l g := by
  induction l with
  | nil => simp [tot]
  | cons a l ih => rw [tot_cons,tot_cons,tot_cons,ih]; omega

private theorem tot_mul {A : Type} (l : List A) (k : Nat) (f : A → Nat) :
    tot l (fun a => k*f a) = k*tot l f := by
  induction l with
  | nil => simp [tot]
  | cons a l ih => rw [tot_cons,tot_cons,ih,Nat.mul_add]

private theorem tot_const {A : Type} (l : List A) (k : Nat) :
    tot l (fun _ => k) = k*l.length := by
  induction l with
  | nil => simp [tot]
  | cons a l ih => rw [tot_cons,ih,List.length_cons,Nat.mul_succ]; omega

private theorem tot_swap {A B : Type} (l : List A) (s : List B) (f : A → B → Nat) :
    tot l (fun x => tot s (f x)) = tot s (fun y => tot l (fun x => f x y)) := by
  induction l with
  | nil => simp [tot,List.map_const',List.sum_replicate_nat]
  | cons a l ih =>
    rw [tot_cons,ih]
    simp only [tot_cons,tot_add]

private theorem tot_flat {A B : Type} (l : List A) (g : A → List B) (f : B → Nat) :
    tot (l.flatMap g) f = tot l (fun a => tot (g a) f) := by
  induction l with
  | nil => simp [tot]
  | cons a l ih =>
    simp only [tot,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]

private theorem tot_map {A B : Type} (l : List A) (g : A → B) (f : B → Nat) :
    tot (l.map g) f = tot l (fun a => f (g a)) := by
  simp [tot,List.map_map,Function.comp_def]

def draws (L : List V) : Nat → List (List V)
  | 0 => [[]]
  | n+1 => L.flatMap fun x => (draws L n).map (fun s => x::s)

private theorem tot_draw (L : List V) (n : Nat) (f : List V → Nat) :
    tot (draws L (n+1)) f =
      tot L (fun x => tot (draws L n) (fun s => f (x::s))) := by
  rw [draws,tot_flat]
  simp only [tot_map]

theorem draws_len (L : List V) (n : Nat) : (draws L n).length = L.length^n := by
  induction n with
  | zero => simp [draws]
  | succ n ih =>
    have h := tot_draw L n (fun _ => 1)
    simp only [tot_const,Nat.one_mul,ih] at h
    rw [h,Nat.pow_succ]

theorem draws_mem {L s : List V} {n : Nat} (h : s ∈ draws L n) :
    s.length = n ∧ s ⊆ L := by
  induction n generalizing s with
  | zero =>
    have : s=[] := by simpa [draws] using h
    simp [this]
  | succ n ih =>
    rw [draws] at h
    obtain ⟨x,hx,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht',rfl⟩ := List.mem_map.mp ht
    have hi := ih ht'
    exact ⟨by simp [hi.1],List.cons_subset.mpr ⟨hx,hi.2⟩⟩

/-- One contribution per deletion position, not per distinct value. -/
def pivotal (f : V → List V → Bool) : List V → List V
  | [] => []
  | x::s =>
    let rest := pivotal (fun y t => f y (x::t)) s
    if f x s then x::rest else rest

private theorem pivotal_length (f : V → List V → Bool) (x : V) (s : List V) :
    (pivotal f (x::s)).length = (if f x s then 1 else 0) +
      (pivotal (fun y t => f y (x::t)) s).length := by
  rw [pivotal]
  split <;> simp <;> omega

theorem pivotal_witness (f : V → List V → Bool) {S : List V} {x : V}
    (h : x ∈ pivotal f S) :
    ∃ s : List V, s ⊆ S ∧ S ⊆ x::s ∧ x ∈ S ∧ f x s = true := by
  induction S generalizing f with
  | nil => simp [pivotal] at h
  | cons y S ih =>
    by_cases hy : x=y ∧ f y S=true
    · obtain ⟨rfl,hf⟩ := hy
      exact ⟨S,List.subset_cons_of_subset x (List.Subset.refl _),
        List.Subset.refl _,List.mem_cons_self,hf⟩
    have hm : x ∈ pivotal (fun z s => f z (y::s)) S := by
      rw [pivotal] at h
      split at h
      · rw [List.mem_cons] at h; grind
      · exact h
    obtain ⟨s,hs,ht,hx,hf⟩ := ih _ hm
    refine ⟨y::s,?_,?_,List.mem_cons_of_mem y hx,hf⟩
    · intro z hz
      simp at hz ⊢
      exact hz.imp_right (fun h => hs h)
    · intro z hz
      simp at hz ⊢
      rcases hz with rfl | h
      · exact .inr (.inl rfl)
      · have h' := ht h
        simp at h'
        grind

theorem pivotal_distinct (f : V → List V → Bool)
    (h : ∀ x s, x ∈ s → f x s = false) (S : List V) : (pivotal f S).Nodup := by
  induction S generalizing f with
  | nil => simp [pivotal]
  | cons x S ih =>
    have hi := ih (fun y t => f y (x::t))
      (fun y t ht => h y (x::t) (List.mem_cons_of_mem x ht))
    have hn : x ∉ pivotal (fun y t => f y (x::t)) S := by
      intro hx
      obtain ⟨s,_,_,_,hs⟩ := pivotal_witness _ hx
      have := h x (x::s) List.mem_cons_self
      grind
    rw [pivotal]
    split
    · exact List.nodup_cons.mpr ⟨hn,hi⟩
    · exact hi

def hit (b : Bool) : Nat := if b then 1 else 0

def conflicts (L : List V) (f : V → List V → Bool) (s : List V) : Nat :=
  tot L (fun x => hit (f x s))

private theorem piv_rec (L : List V) (f : V → List V → Bool) (n : Nat) :
    tot (draws L (n+1)) (fun S => (pivotal f S).length) =
    tot (draws L n) (conflicts L f) +
      tot L (fun x => tot (draws L n)
        (fun s => (pivotal (fun y t => f y (x::t)) s).length)) := by
  rw [tot_draw]
  simp only [pivotal_length,tot_add]
  have he := tot_swap L (draws L n) (fun x s => hit (f x s))
  exact congrArg (fun a => a + _) he

/-- Exact insertion count over uniform independent samples of size n.
It does not require exchangeability of f: deletion restores list order. -/
theorem insertion_count (L : List V) (f : V → List V → Bool) (n : Nat) :
    tot (draws L (n+1)) (fun S => (pivotal f S).length) =
      (n+1) * tot (draws L n) (conflicts L f) := by
  induction n generalizing f with
  | zero =>
    rw [piv_rec]
    simp [tot,draws,pivotal,List.map_const',List.sum_replicate_nat]
  | succ n ih =>
    rw [piv_rec]
    have he (x : V) := ih (fun y t => f y (x::t))
    simp only [he,tot_mul]
    have hdraw := tot_draw L n (conflicts L f)
    have eq : tot L (fun x => tot (draws L n) (conflicts L (fun y t => f y (x::t)))) =
        tot (draws L (n+1)) (conflicts L f) := hdraw.symm
    rw [eq,Nat.succ_mul (n+1)]
    omega

/-- Keeping these at most four lines preserves a chamber based at a fixed
mark. A sentinel or a boundary of the bounding rectangle costs no line. -/
def Protected (L : List V) (cell : List V → C) : Prop :=
  ∀ T : List V, T ⊆ L → ∃ P : List V, P.length ≤ 4 ∧ P ⊆ T ∧
    ∀ S : List V, P ⊆ S → S ⊆ T → cell S = cell T

/-- An inserted line is charged only if the open chamber changes. -/
def Changes (L : List V) (cell : List V → C) (f : V → List V → Bool) : Prop :=
  (∀ x s, x ∈ s → f x s = false) ∧
  (∀ x ∈ L, ∀ s : List V, s ⊆ L → f x s = true → cell s ≠ cell (x::s))

theorem four_deletions {L : List V} {cell : List V → C} {f : V → List V → Bool}
    (hp : Protected L cell) (hf : Changes L cell f)
    {T : List V} (hT : T ⊆ L) : (pivotal f T).length ≤ 4 := by
  obtain ⟨P,hn,hs,hkeep⟩ := hp T hT
  apply Nat.le_trans _ hn
  apply (pivotal_distinct f hf.1 T).length_le_of_subset
  intro x hx
  obtain ⟨s,ha,hb,hx',hf'⟩ := pivotal_witness f hx
  apply Classical.byContradiction
  intro hne
  have hps : P ⊆ s := by
    intro y hy
    have hy' := hb (hs hy)
    simp at hy'
    grind
  have ha' : x::s ⊆ T := List.cons_subset.mpr ⟨hx',ha⟩
  have hps' := List.subset_cons_of_subset x hps
  have h₁ := hkeep s hps ha
  have h₂ := hkeep (x::s) hps' ha'
  exact hf.2 x (hT hx') s (List.Subset.trans ha hT) hf' (h₁.trans h₂.symm)

theorem average_conflicts {L : List V} {cell : List V → C} {f : V → List V → Bool}
    (hp : Protected L cell) (hf : Changes L cell f)
    (k m : Nat) (hk : L.length ≤ m*(k+1)) :
    tot (draws L k) (conflicts L f) ≤ 4*m*L.length^k := by
  have hb : tot (draws L (k+1)) (fun S => (pivotal f S).length) ≤
      tot (draws L (k+1)) (fun _ => 4) :=
    tot_mono fun S hS => four_deletions hp hf (draws_mem hS).2
  rw [insertion_count,tot_const,draws_len,Nat.pow_succ] at hb
  have hm := Nat.mul_le_mul_left (4*L.length^k) hk
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
  apply Nat.le_trans hb
  grind

/-- Number of sampled lines through the designated mark, counting repetitions. -/
def touching (g : V → Bool) (s : List V) : Nat := tot s (fun x => hit (g x))

theorem touching_count (L : List V) (g : V → Bool) (k : Nat) :
    L.length * tot (draws L k) (touching g) = k * touching g L * L.length^k := by
  induction k with
  | zero => simp [draws,touching,tot]
  | succ k ih =>
    have htot : tot (draws L (k+1)) (touching g) =
        L.length^k * touching g L + L.length * tot (draws L k) (touching g) := by
      rw [tot_draw]
      have h (x : V) (s : List V) : touching g (x::s) = hit (g x) + touching g s :=
        tot_cons _ _ _
      simp only [h,tot_add,tot_const,draws_len]
      have hm (x : V) : hit (g x) * L.length^k = L.length^k * hit (g x) := Nat.mul_comm _ _
      simp only [hm,tot_mul]
      unfold touching
      grind
    rw [htot,ih,Nat.succ_mul,Nat.pow_succ]
    grind

theorem average_touching {L : List V} {g : V → Bool} (h : touching g L ≤ 4)
    (hl : 0 < L.length) (k m : Nat) (hk : k*m ≤ L.length) :
    m * tot (draws L k) (touching g) ≤ 4*L.length^k := by
  have hb := Nat.mul_le_mul_right (L.length^k) (Nat.mul_le_mul hk h)
  apply Nat.le_of_mul_le_mul_left _ hl
  rw [← Nat.mul_assoc, Nat.mul_comm L.length m,Nat.mul_assoc, touching_count]
  grind

def kept (L : List V) (g : V → Bool) (f : V → List V → Bool) (m : Nat) (s : List V) :
    Bool := decide (touching g s = 0 ∧ conflicts L f s ≤ 16*m)

private theorem cost_point (L : List V) (g : V → Bool)
    (f : V → List V → Bool) (m : Nat) (s : List V) :
    16*m ≤ 16*m * hit (kept L g f m s) + conflicts L f s + 16*m * touching g s := by
  by_cases h : touching g s = 0 ∧ conflicts L f s ≤ 16*m
  · simp [kept,h,hit]
  · have h₀ : hit (kept L g f m s) = 0 := by simp [kept,h,hit]
    by_cases h₁ : touching g s = 0
    · omega
    · have := Nat.mul_le_mul_left (16*m) (show 1 ≤ touching g s by omega)
      omega

theorem average_kept {L : List V} {cell : List V → C} {f : V → List V → Bool}
    (hp : Protected L cell) (hf : Changes L cell f) {g : V → Bool}
    (h : touching g L ≤ 4) (hl : 0 < L.length)
    (k m : Nat) (hm : 16 ≤ m) (hk : k*m ≤ L.length) (hk' : L.length ≤ m*(k+1)) :
    (draws L k).length ≤ 2 * tot (draws L k) (fun s => hit (kept L g f m s)) := by
  have hc := average_conflicts hp hf k m hk'
  have ht := average_touching h hl k m hk
  have hs := tot_mono (l := draws L k) (f := fun _ => 16*m)
    (g := fun s => 16*m*hit (kept L g f m s) + conflicts L f s + 16*m*touching g s)
    (fun s _ => cost_point L g f m s)
  rw [tot_const,tot_add,tot_add,tot_mul,tot_mul,draws_len] at hs
  have h₁ := Nat.mul_le_mul_right (L.length^k) hm
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 8*m)
  rw [draws_len]
  grind

private theorem filter_count {A : Type} (l : List A) (p : A → Bool) :
    tot l (fun e => hit (p e)) = (l.filter p).length := by
  induction l with
  | nil => simp [tot]
  | cons x l ih =>
    rw [tot_cons,List.filter_cons,ih]
    cases h : p x <;> simp [hit,Nat.add_comm]

private theorem best {A : Type} (l : List A) (f : A → Nat) (hl : 0 < l.length)
    (k d : Nat) (ha : k * l.length ≤ d * tot l f) :
    ∃ a ∈ l, k ≤ d * f a := by
  apply Classical.byContradiction
  intro h
  have hb (a : A) (ha : a ∈ l) : d*f a + 1 ≤ k :=
    Nat.lt_of_not_ge (fun hc => h ⟨a,ha,hc⟩)
  have hc := tot_mono (l := l) (f := fun a => d*f a+1) (g := fun _ => k) hb
  rw [tot_add,tot_mul,tot_const,tot_const] at hc
  omega

/-- A single sample retaining at least half the designated records. This
output simultaneously controls the number of conflicts at each retained
record and ensures no sampled identity passes through such a record. -/
theorem common_sample (L : List V) (marks : List M) (m : Nat)
    (hm : 16 ≤ m) (hl : m ≤ L.length)
    (cell : M → List V → C) (g : M → V → Bool) (f : M → V → List V → Bool)
    (protect : ∀ z ∈ marks, Protected L (cell z))
    (change : ∀ z ∈ marks, Changes L (cell z) (f z))
    (sat : ∀ z ∈ marks, touching (g z) L ≤ 4) :
    ∃ (s : List V) (good : List M),
      s.length = L.length/m ∧ s ⊆ L ∧ good.Sublist marks ∧
      marks.length ≤ 2*good.length ∧
      ∀ z ∈ good, touching (g z) s = 0 ∧ conflicts L (f z) s ≤ 16*m := by
  let k := L.length/m
  let ds := draws L k
  let ok := fun s z => kept L (g z) (f z) m s
  let count := fun s => (marks.filter (ok s)).length
  have hk : k*m ≤ L.length := Nat.div_mul_le_self _ _
  have hk' : L.length ≤ m*(k+1) :=
    Nat.le_of_lt (Nat.lt_mul_div_succ _ (by omega : 0 < m))
  have h₁ : tot marks (fun _ => ds.length) ≤
      tot marks (fun z => 2 * tot ds (fun s => hit (ok s z))) := by
    apply tot_mono
    intro z hz
    exact average_kept (protect z hz) (change z hz) (sat z hz) (by omega) k m hm hk hk'
  rw [tot_const,tot_mul] at h₁
  have h₂ := tot_swap marks ds (fun z s => hit (ok s z))
  rw [h₂,Nat.mul_comm] at h₁
  have h₃ : tot ds (fun s => tot marks (fun z => hit (ok s z))) = tot ds count := by
    have hid (s : List V) : tot marks (fun z => hit (ok s z)) = count s :=
      filter_count marks (ok s)
    exact congrArg (tot ds) (funext hid)
  rw [h₃] at h₁
  have h₄ : 0 < ds.length := by
    unfold ds
    rw [draws_len]
    exact Nat.pow_pos (by omega)
  obtain ⟨s,hs,hb⟩ := best ds count h₄ marks.length 2 h₁
  have h' := draws_mem hs
  refine ⟨s,marks.filter (ok s),h'.1,h'.2,List.filter_sublist,hb,?_⟩
  intro z hz
  exact of_decide_eq_true (List.mem_filter.mp hz).2

private theorem bucket {A B : Type} [DecidableEq B] (records : List A)
    (cells : List B) (key : A → B) (h : ∀ a ∈ records, key a ∈ cells) :
    records.length ≤ tot cells (fun c =>
        (records.filter fun a => decide (key a = c)).length) := by
  have lt (c : B) : (records.filter fun a => decide (key a = c)).length =
      tot records (fun a => hit (decide (key a = c))) :=
    (filter_count records _).symm
  have hp (a : A) (ha : a ∈ records) : 1 ≤ tot cells (fun c => hit (decide (key a = c))) := by
    rw [filter_count]
    have mem : key a ∈ cells.filter fun c => decide (key a = c) :=
      List.mem_filter.mpr ⟨h a ha,by simp⟩
    exact List.length_pos_of_mem mem
  have h₁ := tot_mono (l := records) (f := fun _ => 1)
    (g := fun a => tot cells (fun c => hit (decide (key a = c)))) hp
  rw [tot_const,Nat.one_mul] at h₁
  simp only [lt]
  exact Nat.le_trans h₁ (Nat.le_of_eq (tot_swap records cells
    (fun a c => hit (decide (key a = c)))))

/-- Number of occupied names in a sample of k lines. It suffices to supply
a list of at most 3k² names covering all unsampled designated marks. -/
def SweepBound (L : List V) (marks : List M)
    (cell : M → List V → C) (g : M → V → Bool) : Prop :=
  ∀ s : List V, s ⊆ L → 0 < s.length →
    ∃ names : List C, names.length ≤ 3*s.length*s.length ∧
      ∀ z ∈ marks, touching (g z) s = 0 → cell z s ∈ names

/-- Lines through any other unsampled mark assigned to this open chamber
are among this chamber's conflicts, in original line identities. -/
def Backing (L : List V) (marks : List M)
    (cell : M → List V → C) (g : M → V → Bool) (f : M → V → List V → Bool) : Prop :=
  ∀ s : List V, s ⊆ L → ∀ z ∈ marks, ∀ z' ∈ marks,
    touching (g z) s = 0 → touching (g z') s = 0 → cell z s = cell z' s →
    ∀ v ∈ L, g z' v = true → f z v s = true

private theorem dense_bucket {A B : Type} (records : List A) (hpos : 0 < records.length)
    (cells : List B) (key : A → B) (h : ∀ a ∈ records, key a ∈ cells) :
    ∃ (z : A) (l : List A), z ∈ l ∧ l.Sublist records ∧
      records.length ≤ cells.length * l.length ∧ ∀ a ∈ l, key z = key a := by
  classical
  have hn : 0 < cells.length := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil records
      (by intro eq; rw [eq] at hpos; simp at hpos)
    exact List.length_pos_of_mem (h a ha)
  let group := fun c => records.filter fun a => decide (key a = c)
  have hb := bucket records cells key h
  have hav := Nat.mul_le_mul_left cells.length hb
  rw [Nat.mul_comm cells.length records.length] at hav
  obtain ⟨c,_,hc⟩ := best cells (fun c => (group c).length) hn records.length cells.length hav
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil (group c) (by intro he; rw [he,List.length_nil,Nat.mul_zero] at hc; omega)
  refine ⟨z,group c,hz,List.filter_sublist,hc,?_⟩
  intro a ha
  have hz' := of_decide_eq_true (List.mem_filter.mp hz).2
  have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
  exact hz'.trans ha'.symm

/-- The explicit interface supplied by the geometric arrangement.
No average-case bound or existence of a dense subconfiguration is assumed. -/
structure ChamberData (L : List V) (marks : List M) (C : Type) where
  cell : M → List V → C
  incident : M → V → Bool
  conflict : M → V → List V → Bool
  protect : ∀ z ∈ marks, Protected L (cell z)
  change : ∀ z ∈ marks, Changes L (cell z) (conflict z)
  saturation : ∀ z ∈ marks, touching (incident z) L ≤ 4
  sweep : SweepBound L marks cell incident
  backing : Backing L marks cell incident conflict

private theorem scaled_count {m n b k p q a : Nat}
    (h₁ : p ≤ 2*q) (h₂ : q ≤ b*a) (h₃ : b ≤ 3*k*k) (h₄ : k*m ≤ n) :
    p*m*m ≤ 6*n*n*a := by
  have he := Nat.le_trans h₁ (Nat.mul_le_mul_left _ (Nat.le_trans h₂
    (Nat.mul_le_mul_right _ h₃)))
  have ht := Nat.mul_le_mul_right m (Nat.mul_le_mul_right m he)
  have hh := Nat.mul_le_mul_right a (Nat.mul_le_mul_left 6 (Nat.mul_self_le_mul_self h₄))
  grind

/-- Localization of genuine identity records. At least
marks.length * m² / (6*L.length²) records survive on at most 16m lines. -/
theorem ChamberData.localize {L : List V} {marks : List M} (H : ChamberData L marks C)
    (m : Nat) (hm : 16 ≤ m) (hl : m ≤ L.length) (hp : 0 < marks.length) :
    ∃ (U : List V) (l : List M), U.Sublist L ∧ U.length ≤ 16*m ∧
      l.Sublist marks ∧ 0 < l.length ∧ marks.length*m*m ≤ 6*L.length*L.length*l.length ∧
      ∀ z ∈ l, ∀ v ∈ L, H.incident z v = true → v ∈ U := by
  obtain ⟨s,good,hk,hs,hg,hc,hok⟩ := common_sample L marks m hm hl H.cell H.incident
    H.conflict H.protect H.change H.saturation
  have hpos : 0 < s.length := by rw [hk]; exact Nat.div_pos hl (by omega)
  obtain ⟨names,hn,hcover⟩ := H.sweep s hs hpos
  have hnames : ∀ z ∈ good, H.cell z s ∈ names :=
    fun z hz => hcover z (hg.subset hz) (hok z hz).1
  obtain ⟨z,l,hz,hlg,hsize,hkey⟩ := dense_bucket good (by omega) names
    (fun z => H.cell z s) hnames
  have hzg := hlg.subset hz
  let U := L.filter fun v => H.conflict z v s
  have hU : U.length ≤ 16*m := by
    unfold U
    rw [← filter_count]
    exact (hok z hzg).2
  have hk' : s.length*m ≤ L.length := by rw [hk]; exact Nat.div_mul_le_self _ _
  refine ⟨U,l,List.filter_sublist,hU,hlg.trans hg,List.length_pos_of_mem hz,
    scaled_count hc hsize hn hk',?_⟩
  intro z' hz' v hv hv'
  have hzg' := hlg.subset hz'
  have hb := H.backing s hs z (hg.subset hzg) z' (hg.subset hzg') (hok z hzg).1
    (hok z' hzg').1 (hkey z' hz') v hv hv'
  exact List.mem_filter.mpr ⟨hv,hb⟩

open Lean.Grind CapChart101 CapRoles101

private theorem localized_count {p m n a b : Nat} (h : p*m*m ≤ 6*n*n*a)
    (ha : a ≤ 256*b) : p*m*m ≤ 1536*n*n*b := by
  have he := Nat.mul_le_mul_left (6*n*n) ha
  grind

def Supported {L : List V} {marks : List M} (D : ChamberData L marks C)
    (p : M → Quad V) : Prop :=
  ∀ e ∈ marks, ∀ v, (p e).Uses v → v ∈ L ∧ D.incident e v = true

private theorem supported_renaming {L : List V} {marks : List M}
    {D : ChamberData L marks C} {p : M → Quad V} (h : Supported D p)
    {e : M} (he : e ∈ marks) {U : List V}
    (hU : ∀ v ∈ L, D.incident e v = true → v ∈ U)
    {q : Quad V} (hr : (p e).Renames q) : q.InList U := by
  have hs (v : V) (hv : q.Uses v) : v ∈ U := by
    have hi := h e he v (hr.uses hv)
    exact hU v hi.1 hi.2
  exact ⟨hs q.a (.inl rfl), hs q.b (.inr (.inl rfl)), hs q.c (.inr (.inr (.inl rfl))),
    hs q.d (.inr (.inr (.inr rfl)))⟩

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]
  [OrderedRing R]

/-- Composition with CapRoles101 and CapChart101, on the original records.
The geometric certificate, not a density conclusion, is required from the
line arrangement. The coordinate input is a two-near/two-far subfamily. -/
theorem localized_split (L : List V) (marks : List M) (D : ChamberData L marks C)
    (m : Nat) (hm : 16 ≤ m) (hl : m ≤ L.length) (hp : 0 < marks.length)
    (x y : V → R) (z H ε : R) (p : M → Quad V) (hs : Supported D p)
    (hcap : Cap L x y) (hH : 0 < H) (hε : 0 < ε) (he : 2*ε < 1)
    (hN : 100^((16*m)*(16*m))*(8*ε) < 1)
    (hw : ∀ e ∈ marks, Wide L x y z H (width H ε) (p e).a (p e).b (p e).c (p e).d)
    (hpair : PairUnique marks p) (hnd : marks.Nodup) (hL : L.Nodup) :
    ∃ (U : List V) (l l' : List M) (q : M → Quad V) (role : V → Role) (t : R),
      U.Sublist L ∧ U.Nodup ∧ U.length ≤ 16*m ∧ l.Sublist marks ∧
      Selection L x y z t ε l p role l' q ∧ l'.Sublist marks ∧ l'.Nodup ∧
      0 < l'.length ∧ marks.length*m*m ≤ 1536*L.length*L.length*l'.length ∧
      PairUnique l' q ∧ (∀ e ∈ l', (q e).InList U) ∧
      ∀ u : List V, u ⊆ U → u.Nodup → 5 ≤ u.length →
      ∀ records : List M, records ⊆ l' → records ≠ [] → (∀ e ∈ records, (q e).InList u) →
        ∃ rel, Split R u role (Edges records q) rel := by
  obtain ⟨U,l,hU,hu,hsub,hlp,hcnt,hflags⟩ := D.localize m hm hl hp
  have hpairs : PairUnique l p := fun e he f hf =>
    hpair e (hsub.subset he) f (hsub.subset hf)
  obtain ⟨_,t,r,l',q,sel,hP,hnd',hrest⟩ := finite_chart_interface L x y z H ε l p (16*m)
    hcap hH hε he hN (fun e he => hw e (hsub.subset he)) hpairs (hnd.sublist hsub)
  have hcnt' := sel.count
  have hl' := sel.sub.trans hsub
  refine ⟨U,l,l',q,r,t,hU,hL.sublist hU,hu,hsub,sel,hl',hnd',by omega,
    localized_count hcnt hcnt',hP,?_,?_⟩
  · intro e he
    exact supported_renaming hs (hl'.subset he) (hflags e (sel.sub.subset he)) (sel.rename e he)
  · intro u hu' hdu hlen
    have hlen' := Nat.le_trans (hdu.length_le_of_subset hu') hu
    exact hrest u (List.Subset.trans hu' hU.subset) hlen' hdu hlen

end CapChamber101

#print axioms CapChamber101.pivotal_distinct
#print axioms CapChamber101.insertion_count
#print axioms CapChamber101.four_deletions
#print axioms CapChamber101.average_conflicts
#print axioms CapChamber101.touching_count
#print axioms CapChamber101.average_kept
#print axioms CapChamber101.common_sample
#print axioms CapChamber101.ChamberData.localize
#print axioms CapChamber101.localized_split
