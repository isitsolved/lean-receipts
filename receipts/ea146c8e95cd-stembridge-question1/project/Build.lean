import Cancel
namespace Orbit
noncomputable section
open Cho Classical
set_option linter.unusedVariables false
variable {s t : Board} {z : Int} {n : Nat}
theorem sumNN (l : List Nat) (f : Nat → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ (l.map f).sum ∧ ∀ i ∈ l, f i ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons]
    have := h i
    refine ⟨by omega,?_⟩
    intro j hj; rcases List.mem_cons.mp hj with rfl|a
    · omega
    · have := ih.2 j a; omega
theorem dpPos (ne : s.l ≠ []) (p : DP s z) : 0 < z := by
  let i := s.l.min ne
  have a : i ∈ s := List.min_mem ne
  have u : i ≤ p.val.val.f i := List.min_le_of_mem (p.val.val.mem a)
  have b : i < p.val.val.f i := by have := p.val.property _ a; omega
  have h := (sumNN s.l (p.val.val.cost false) (by intro j; simp [Perm.cost,e]; split <;> omega)).2 i a
  change _ ≤ p.val.val.wt false at h
  rw [p.property] at h; simp [Perm.cost,e,b] at h; omega
theorem dcPos (ne : s.l ≠ []) (p : DC s z) : 0 < z := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
  have u := p.val.property i hi
  have v := p.val.val.bound i hi
  have h := p.val.val.good
  have a := p.property
  unfold Paint.wt at a
  cases eq : p.val.val.f with
  | nil => simp [eq] at v; omega
  | cons j f =>
    rw [eq] at h a
    have d : 0 < j := (h 0 (by simp)).1
    rw [List.sum_cons] at a; omega
theorem emptyF (em : s.l=[]) (c : Paint s) : c.f=[] := by
  have h := c.good
  cases eq : c.f with
  | nil => rfl
  | cons j l =>
    rw [eq] at h
    have v := (h 0 (by simp)).2; simp [freq,em] at v

def nilIso (em : s.l=[]) (z : Int) : Iso (DP s z) (DC s z) := by
  have no (i : Nat) (a : i ∈ s) : False := by change i ∈ s.l at a; simp [em] at a
  let p : Der s := ⟨⟨id,by simp,fun _ _ => rfl⟩,fun i h => (no i h).elim⟩
  let c : Core s := ⟨⟨fun _ => 0,[],by simp,by simp,by simp [Good]⟩,fun i h => (no i h).elim⟩
  refine ⟨fun x => ⟨c,?_⟩,fun x => ⟨p,?_⟩,?_,?_⟩
  · rw [← x.property]; simp [c,Paint.wt,Perm.wt,em]
  · rw [← x.property]; simp [Perm.wt,em,Paint.wt,emptyF em]
  · intro x; apply Subtype.ext; apply Subtype.ext; apply Perm.ext; intro i a; exact (no i a).elim
  · intro x; apply Subtype.ext; apply Subtype.ext; apply Paint.ext
    · intro i a; exact (no i a).elim
    · exact (emptyF em _).trans (emptyF em _).symm

def scopeN (n : Nat) (s : Board) (z : Int) := s.l.length+z.toNat < n
theorem ready (ne : s.l ≠ []) {a : Nat} (hs : scopeN (n+1) s (a+1 : Int)) :
    Ready (scopeN n) s (a:Int) := by
  refine ⟨ne,?_,?_⟩
  · intro m
    have := m.val.length
    unfold scopeN at *; simp only [bonus,Bool.false_eq_true,if_false]; omega
  · intro m
    have := m.val.length; have := m.property rfl
    unfold scopeN at *; simp only [bonus,if_true]; omega

def buildIso (d : Solution (scopeN n)) (s : Board) (z : Int) (hs : scopeN (n+1) s z) :
    Iso (DP s z) (DC s z) :=
  if em : s.l=[] then nilIso em z else
    match z with
    | .ofNat (a+1) => solveStep d (ready (a:=a) em hs)
    | .ofNat 0 => ⟨fun p => False.elim (by have := dpPos em p; simp at this),
        fun p => False.elim (by have := dcPos em p; simp at this),
        fun p => by have := dpPos em p; simp at this,fun p => by have := dcPos em p; simp at this⟩
    | .negSucc a => ⟨fun p => False.elim (by have := dpPos em p; simp at this),
        fun p => False.elim (by have := dcPos em p; simp at this),
        fun p => by have := dpPos em p; simp at this,fun p => by have := dcPos em p; simp at this⟩
theorem spin_len (r : Spin s t) : s.l.length=t.l.length := by simpa using r.perm.length_eq

def build (d : Solution (scopeN n)) : Solution (scopeN (n+1)) where
  iso := buildIso d
  des := by
    intro s z hs p i j ed
    have ne := List.ne_nil_of_mem (show i ∈ s.l from ed.1)
    have a := dpPos ne p
    have eq : z = ((z-1).toNat:Int)+1 := by omega
    generalize (z-1).toNat = k at eq
    subst z
    rw [buildIso,dif_neg ne]
    exact step_des d (ready ne hs) p ed
  nat := by
    intro s t z hs ht p q r h
    by_cases ne : s.l=[]
    · have nt : t.l=[] := List.length_eq_zero_iff.mp (by rw [← spin_len r,ne]; rfl)
      refine ⟨(emptyF ne _).trans (emptyF nt _).symm,?_⟩
      intro i hi; change i ∈ s.l at hi; simp [ne] at hi
    have nt : t.l≠[] := by
      intro b; exact ne (List.length_eq_zero_iff.mp (by rw [spin_len r,b]; rfl))
    have a := dpPos ne p
    have eq : z = ((z-1).toNat:Int)+1 := by omega
    generalize (z-1).toNat = k at eq
    subst z
    rw [buildIso,dif_neg ne,buildIso,dif_neg nt]
    exact step_nat d (ready ne hs) (ready nt ht) h

def stages : (n : Nat) → Solution (scopeN n)
  | 0 => ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h),
    fun h => False.elim (Nat.not_lt_zero _ h),
    fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | n+1 => build (stages n)
def depth (s : Board) (z : Int) := s.l.length+z.toNat+1
theorem enough (s : Board) (z : Int) : scopeN (depth s z) s z := Nat.lt_succ_self _
def total : Solution (fun _ _ => True) where
  iso s z _ := (stages (depth s z)).iso s z (enough s z)
  des := by intro s z _ p i j h; exact (stages _).des (enough s z) p h
  nat := by
    intro s t z _ _ p q r h
    have e : depth s z=depth t z := by simp [depth,spin_len r]
    suffices aux : ∀ a b (ha : scopeN a s z) (hb : scopeN b t z), a=b →
        Echo r (((stages a).iso s z ha).f p).val.val (((stages b).iso t z hb).f q).val.val from
      aux _ _ _ _ e
    intro a b ha hb eq; subst b; exact (stages _).nat ha hb h
end
end Orbit
