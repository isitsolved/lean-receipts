import Wave
set_option autoImplicit false
namespace Wave
variable {P Q : Cells} {l r a b : Int} {t u : Nat}

/-- The two diagonal corners are last, with all ties allowed. -/
structure Ready (l r : Int) (P : Cells) (t : Nat) : Prop where
  le : l ≤ r
  bound : Sub P (Box l r)
  full : Sub (Box l r) (run P t)
  last : ∀ s, s < t → ¬run P s l l ∧ ¬run P s r r

theorem isolated (h : Ready a b Q t) (e : Sub P (Cap a b Q)) :
    ∀ s, s ≤ t → Sub (run P s) (Cap a b (run Q s)) := by
  intro s
  induction s with
  | zero => exact fun _ => e
  | succ s ih =>
    intro hs i j p
    have d := h.last s hs
    exact cap_step h.le d.1 d.2 (mono (ih (by omega)) 1 p)

/-- A run of adjacent diagonal components, including its slowest component. -/
structure Row (l r : Int) (P : Cells) (t : Nat) : Prop where
  le : l ≤ r
  bound : Sub P (Box l r)
  ends : run P t l l ∧ run P t r r
  diag : ∀ x, l ≤ x → x ≤ r → run P (t+1) x x
  slow : ∃ a b Q, l ≤ a ∧ b ≤ r ∧ Ready a b Q t ∧ Sub P (Cap a b Q)
    ∧ (a = l ∨ l+2 ≤ a) ∧ (b = r ∨ b+2 ≤ r)

theorem one (h : Ready l r P t) : Row l r P t := by
  have := h.le
  refine ⟨this,h.bound,⟨h.full (by unfold Box; omega),h.full (by unfold Box; omega)⟩,
    fun x i j => Step.keep (h.full ⟨i,j,i,j⟩),l,r,P,(by omega),(by omega),h,?_,.inl rfl,.inl rfl⟩
  exact fun _ _ p => .inr (.inr ⟨h.bound p,p⟩)

theorem point (l : Int) : Ready l l (dot l) 0 := by
  refine ⟨(by omega),?_,?_,by omega⟩
  · intro x y h; unfold dot at h; unfold Box; omega
  · intro x y h; unfold Box at h; change x=l ∧ y=l; omega

theorem cat (f : Row l a P t) (g : Row b r Q u) (adj : b = a+2) :
    Row l r (union P Q) (max t u) := by
  have fl := f.le
  have gr := g.le
  have left : Sub P (union P Q) := fun _ _ h => .inl h
  have right : Sub Q (union P Q) := fun _ _ h => .inr h
  have m : t ≤ max t u := Nat.le_max_left _ _
  have n : u ≤ max t u := Nat.le_max_right _ _
  refine ⟨by omega,?_,⟨later m (mono left t f.ends.1),later n (mono right u g.ends.2)⟩,?_,?_⟩
  · rintro x y (p|q)
    · have h := f.bound p; unfold Box at *; omega
    · have h := g.bound q; unfold Box at *; omega
  · intro x i j
    by_cases v : x ≤ a
    · exact later (Nat.succ_le_succ m) (mono left _ (f.diag x i v))
    by_cases w : b ≤ x
    · exact later (Nat.succ_le_succ n) (mono right _ (g.diag x w j))
    apply Step.diag
    · rw [show x-1=a by omega]; exact later m (mono left t f.ends.2)
    · rw [show x+1=b by omega]; exact later n (mono right u g.ends.1)
  · rcases Nat.le_total u t with d|d
    · rw [show max t u=t by omega]
      obtain ⟨i,j,V,hi,hj,h,k,s,_⟩ := f.slow
      refine ⟨i,j,V,hi,by omega,h,?_,s,.inr (by omega)⟩
      rintro x y (p|q)
      · exact k p
      · have v := g.bound q; unfold Box at v; exact .inr (.inl (by omega))
    · rw [show max t u=u by omega]
      obtain ⟨i,j,V,hi,hj,h,k,_,s⟩ := g.slow
      refine ⟨i,j,V,by omega,hj,h,?_,.inr (by omega),s⟩
      rintro x y (p|q)
      · have v := f.bound p; unfold Box at v; exact .inl (by omega)
      · exact k q

theorem spread (h : Row l r P t) (d : Nat) :
    ∀ i j, Box l r i j → i-j ≤ (d : Int) → j-i ≤ (d : Int) → run P (t+1+d) i j := by
  induction d with
  | zero =>
    intro i j w p q
    rw [show j=i by omega]; exact h.diag i w.1 w.2.1
  | succ d ih =>
    intro i j w p q
    unfold Box at w
    rcases Int.lt_trichotomy i j with v|v|v
    · exact Step.se (ih (i+1) j (by unfold Box; omega) (by omega) (by omega))
        (ih i (j-1) (by unfold Box; omega) (by omega) (by omega))
    · exact Step.keep (ih i j w (by omega) (by omega))
    · exact Step.nw (ih (i-1) j (by unfold Box; omega) (by omega) (by omega))
        (ih i (j+1) (by unfold Box; omega) (by omega) (by omega))

def Exact (l r : Int) (P : Cells) (t : Nat) :=
  Sub (Box l r) (run P t) ∧ ∀ s, Sub (Box l r) (run P s) → t ≤ s

theorem Ready.exactTime (h : Ready l r P t) : Exact l r P t := by
  refine ⟨h.full,fun s w => ?_⟩
  have i := h.le
  exact Nat.le_of_not_gt fun e => (h.last s e).1 (w (by unfold Box; omega))

theorem join (h : Row l a P t) (k : Row b r Q u) (adj : b = a+2) :
    Row l r (union P Q) (max t u) ∧
    ∃ m, l < m ∧ m < r ∧ Sub (run (union P Q) (max t u)) (Front m 0) := by
  have w := cat h k adj
  refine ⟨w,?_⟩
  have hl := h.le
  have kr := k.le
  rcases Nat.le_total u t with d|d
  · rw [show max t u=t by omega]
    obtain ⟨i,j,V,hi,hj,f,g,_,_⟩ := h.slow
    have e : Sub (union P Q) (Cap i j V) := by
      rintro x y (p|q)
      · exact g p
      · have v := k.bound q; unfold Box at v; exact .inr (.inl (by omega))
    have := f.le
    refine ⟨j+1,by omega,by omega,?_⟩
    intro x y p
    have v := isolated f e t (by omega) p
    unfold Cap Box at v; unfold Front; omega
  · rw [show max t u=u by omega]
    obtain ⟨i,j,V,hi,hj,f,g,_,_⟩ := k.slow
    have e : Sub (union P Q) (Cap i j V) := by
      rintro x y (p|q)
      · have v := h.bound p; unfold Box at v; exact .inl (by omega)
      · exact g q
    have := f.le
    refine ⟨i-1,by omega,by omega,?_⟩
    intro x y p
    have v := isolated f e u (by omega) p
    unfold Cap Box at v; unfold Front; omega

theorem clock (h : Row l a P t) (k : Row b r Q u) (adj : b = a+2)
    (n : Nat) (sz : r-l+1 = (n : Int)) :
    Ready l r (flipY (l+r) (union P Q)) (max t u + n) ∧
    Exact l r (union P Q) (max t u + n) := by
  obtain ⟨w,m,i,j,f⟩ := join h k adj
  have fill : Sub (Box l r) (run (union P Q) (max t u+n)) := by
    intro x y p
    rw [show max t u+n=max t u+1+(n-1) by omega]
    unfold Box at p
    exact spread w (n-1) _ _ p (by omega) (by omega)
  have miss (s : Nat) (e : s < max t u+n) :
      ¬run (union P Q) s l r ∧ ¬run (union P Q) s r l := by
    have bnd : Sub (run (union P Q) s) (Front m (s-max t u)) :=
      fun _ _ p => barrier f (s-max t u) (later (by omega : s ≤ max t u+(s-max t u)) p)
    constructor <;> intro p <;> have v := bnd p <;> unfold Front at v <;> omega
  refine ⟨⟨w.le,?_,?_,?_⟩,fill,fun s p => Nat.le_of_not_gt fun q =>
    (miss s q).1 (p (by unfold Box; omega))⟩
  · intro x y p; have v := @w.bound x (l+r-y) p; unfold Box at *; omega
  · intro x y p; rw [flip_iff]; apply fill; unfold Box at *; omega
  · intro s p
    rw [flip_iff,flip_iff,show l+r-l=r by omega,show l+r-r=l by omega]
    exact miss s p

end Wave

