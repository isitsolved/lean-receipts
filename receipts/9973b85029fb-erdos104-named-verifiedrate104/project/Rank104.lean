import Fixed104
/- Elementary finite fiber counts and blocks of thresholds; no sampling. -/
namespace UnitCircleNetwork.Cutting
variable {X Y : Type} {m n t r j b : Nat}

def Qty (P : X → Prop) (n : Nat) :=
  AtMost P n ∧ ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l → P x) ∧ l.length=n

theorem qty {P : X → Prop} (h : AtMost P n) : ∃ k, Qty P k := by
  classical
  induction n with
  | zero => exact ⟨0,h,[],.nil,by simp,rfl⟩
  | succ n ih =>
    by_cases h' : AtMost P n
    · exact ih h'
    have w : ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l → P x) ∧ n < l.length := by
      apply Classical.byContradiction
      intro none
      apply h' (AtMost.of_list ?_)
      exact fun l a b => Nat.le_of_not_lt (fun u => none ⟨l,a,b,u⟩)
    obtain ⟨l,a,b,c⟩ := w
    exact ⟨n+1,h,l,a,b,Nat.le_antisymm (h.list l a b) c⟩

theorem Qty.le {P : X → Prop} (p : Qty P m) (h : AtMost P n) : m ≤ n := by
  obtain ⟨l,a,b,rfl⟩ := p.2
  exact h.list l a b

theorem Qty.plus {P Q : X → Prop} (p : Qty P m)
    (z : AtMost (fun x => P x ∨ Q x) n) :
    AtMost (fun x => Q x ∧ ¬P x) (n-m) := by
  obtain ⟨l,a,b,rfl⟩ := p.2
  apply AtMost.of_list
  intro k u v
  have t : (l++k).Nodup := List.nodup_append.mpr
    ⟨a,u,fun x hx y hy e => (v _ hy).2 (e ▸ b _ hx)⟩
  have w := z.list (l++k) t fun x hx =>
    (List.mem_append.mp hx).imp (b _) (fun i => (v _ i).1)
  rw [List.length_append] at w
  omega

def balanced (P Q : X → Prop) (t : Nat) :=
  ∀ b, AtMost (fun x => Q x ∧ ¬P x) b → AtMost (fun x => P x ∧ ¬Q x) (b+t)

theorem Qty.bal {P Q : X → Prop} (p : Qty P m) (q : Qty Q n)
    (h : m ≤ n+t) : balanced P Q t := by
  intro b e
  have k : AtMost (fun x => Q x ∨ P x) (m+b) := by
    refine (p.1.union e).weaken ?_
    intro x hx
    by_cases a : P x
    · exact Or.inl a
    · exact Or.inr ⟨hx.resolve_right a,a⟩
  exact (q.plus k).increase (by omega)

theorem bins (P : X → Y → Prop) (N : AtMost (fun _ : Y => True) (r*t))
    (pt : 0<t) :
    ∃ c : X → Fin (r+1), ∀ x y, c x=c y → balanced (P x) (P y) t := by
  have w : ∀ x, ∃ k, Qty (P x) k := fun x => qty (N.weaken fun _ _ => trivial)
  let s := fun x => Classical.choose (w x)
  have d : ∀ x, Qty (P x) (s x) := fun x => Classical.choose_spec (w x)
  have h : ∀ x, s x / t < r+1 := by
    intro x
    apply (Nat.div_lt_iff_lt_mul pt).mpr
    have l := (d x).le (N.weaken fun _ _ => trivial)
    rw [Nat.succ_mul]
    omega
  refine ⟨fun x => ⟨_,h x⟩,?_⟩
  intro x y e
  have a : s x / t = s y / t := congrArg Fin.val e
  apply (d x).bal (d y)
  have l := (Nat.div_lt_iff_lt_mul pt).mp (show s x/t < s y/t + 1 by omega)
  rw [Nat.succ_mul] at l
  have := Nat.div_mul_le_self (s y) t
  omega

theorem packets {P : X → Y → Prop} {l : List X} (h : l.Nodup)
    (b : ∀ x, x ∈ l → ¬AtMost (P x) n) :
    ∃ k : List (X × Y), k.Nodup ∧ (∀ a, a ∈ k → a.1 ∈ l ∧ P a.1 a.2) ∧
      l.length*(n+1) ≤ k.length := by
  induction l with
  | nil => exact ⟨[],.nil,by simp,by simp⟩
  | cons x l ih =>
    obtain ⟨a,d⟩ := List.nodup_cons.mp h
    obtain ⟨k,u,v,m⟩ := ih d fun y hy => b y (List.mem_cons_of_mem _ hy)
    have w : ∃ s : List Y, s.Nodup ∧ (∀ y, y ∈ s → P x y) ∧ n < s.length := by
      apply Classical.byContradiction
      intro none
      apply b x (by simp) (AtMost.of_list ?_)
      exact fun s e f => Nat.le_of_not_lt (fun t => none ⟨s,e,f,t⟩)
    obtain ⟨s,e,f,t⟩ := w
    let w := s.map (Prod.mk x)
    have q : ∀ z, z ∈ w → z.1 = x ∧ P z.1 z.2 := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact ⟨rfl,f _ hy⟩
    refine ⟨w++k, List.nodup_append.mpr ⟨Counting.nodupMap e _ (by intro _ _ h; exact congrArg Prod.snd h),u,?_⟩,?_,?_⟩
    · intro z hz z' hz' he
      subst z'
      have j := (q z hz).1
      exact a (j ▸ (v z hz').1)
    · intro z hz
      rcases List.mem_append.mp hz with g|g
      · exact ⟨List.mem_cons.mpr (.inl (q _ g).1),(q _ g).2⟩
      · exact ⟨List.mem_cons_of_mem _ (v _ g).1,(v _ g).2⟩
    · simp only [List.length_append,w,List.length_cons,List.length_map,Nat.succ_mul]
      omega

theorem heavy {P : X → Y → Prop} (h : AtMost (fun z : X × Y => P z.1 z.2) (m*n)) :
    AtMost (fun x => ¬AtMost (P x) n) m := by
  apply AtMost.of_list
  intro l a b
  obtain ⟨k,u,v,w⟩ := packets a b
  have r := Nat.le_trans w (h.list k u (fun z hz => (v z hz).2))
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans r
    (Nat.mul_le_mul_left m (Nat.le_succ n))) (Nat.succ_pos n)

end UnitCircleNetwork.Cutting
/- Rank bins for a list of real heights over a moving base. -/
namespace UnitCircleNetwork.Cutting
open Lean.Grind Chords T4.QE.Grid
variable {F : Type} [Field F] {S : RealSlice F}
  {X Y : Type} {n t r j b k m : Nat}

def changes (I : X → Prop) (P : X → Y → Prop) (y : Y) :=
  ∃ x x', I x ∧ I x' ∧ P x y ∧ ¬P x' y

def Cut (P : X → Y → Prop) (j b : Nat) :=
  ∃ c : X → Fin j, ∀ i, AtMost (changes (fun x => c x=i) P) b

theorem Cut.loosen {P : X → Y → Prop} (h : Cut P j b) (l : j ≤ k) (u : b ≤ m) :
    Cut P k m := by
  obtain ⟨c,w⟩ := h
  refine ⟨fun x => Fin.castLE l (c x),?_⟩
  intro i
  by_cases a : i.val < j
  · refine ((w ⟨i.val,a⟩).increase u).weaken ?_
    rintro y ⟨x,z,hx,hz,t,s⟩
    exact ⟨x,z,Fin.ext (congrArg (@Fin.val k) hx),Fin.ext (congrArg (@Fin.val k) hz),t,s⟩
  · apply T4.emptyBound
    rintro y ⟨x,z,hx,_⟩
    exact a (hx ▸ (c x).isLt)

theorem Cut.combine {P Q W : X → Y → Prop} (a : Cut P j b) (d : Cut Q k m)
    (c : ∀ x x' y, (P x y ↔ P x' y) → (Q x y ↔ Q x' y) → W x y → W x' y) :
    Cut W (j*k) (b+m) := by
  obtain ⟨f,e⟩ := a
  obtain ⟨g,u⟩ := d
  refine ⟨fun x => pair (f x) (g x),?_⟩
  intro i
  by_cases h : ∃ v, pair (f v) (g v)=i
  · obtain ⟨v,rfl⟩ := h
    refine ((e (f v)).union (u (g v))).weaken ?_
    rintro y ⟨x,z,hx,hz,s,t⟩
    obtain ⟨h₁,h₂⟩ := pair_inj hx
    obtain ⟨k₁,k₂⟩ := pair_inj hz
    apply Classical.byContradiction
    intro no
    apply t (c x z y ?_ ?_ s)
    · exact ⟨fun w => Classical.byContradiction (fun v => no (.inl ⟨x,z,h₁,k₁,w,v⟩)),
        fun w => Classical.byContradiction (fun v => no (.inl ⟨z,x,k₁,h₁,w,v⟩))⟩
    · exact ⟨fun w => Classical.byContradiction (fun v => no (.inr ⟨x,z,h₂,k₂,w,v⟩)),
        fun w => Classical.byContradiction (fun v => no (.inr ⟨z,x,k₂,h₂,w,v⟩))⟩
  · apply T4.emptyBound
    rintro y ⟨x,z,hx,_⟩
    exact h ⟨x,hx⟩

def cmp (O : AxisOrder S) (h : X → Y → F) (x : X) (z : Y × Y) :=
  O.lt (h x z.1) (h x z.2)

def reverse (O : AxisOrder S) : AxisOrder S where
  lt := fun x y => O.lt y x
  irrefl := O.irrefl
  trans := fun a b => O.trans b a
  total := fun x y => (O.total y x).imp_right fun t => t.imp_left Eq.symm
  up := O.down
  down := O.up
  mid := by
    intro x y a b t
    obtain ⟨z,e,f,g⟩ := O.mid b a t
    exact ⟨z,e,g,f⟩

def loses (I : X → Prop) (P : X → Y → Prop) (v : X) (y : Y) :=
  P v y ∧ ∃ x, I x ∧ ¬P x y

theorem losses (O : AxisOrder S) (I : X → Prop) (P : X → Y → Prop) (h : X → Y → F)
    (N : AtMost (fun _ : Y => True) n)
    (real : ∀ x y, Real S (h x y))
    (cross : ∀ x y z, P x y → ¬P x z → O.lt (h x y) (h x z))
    (pairs : AtMost (changes I (cmp O h)) (t*b))
    (v : X) (iv : I v)
    (bal : ∀ x, I x → balanced (P v) (P x) t) :
    AtMost (loses I P v) (t+(b+(b+t))) := by
  let B := fun y z => changes I (cmp O h) (z,y)
  have e : AtMost (fun z : Y × Y => B z.1 z.2) (t*b) :=
    AtMost.pull Prod.swap (fun _ _ a => congrArg Prod.swap a) (fun _ w => w) pairs
  have u := heavy (P:=B) e
  let A := fun y => loses I P v y ∧ AtMost (B y) b
  have q : AtMost A (b+(b+t)) := by
    by_cases a : ∃ y, A y
    · obtain ⟨y,hy⟩ := a
      let R := fun z => ∃ y, A y ∧ h v y=z
      have r : AtMost R (n*1) := T4.many (N.weaken (P:=A) fun _ _ => trivial)
        (Q:=fun y z => h v y=z) (fun y _ => (T4.single (h v y)).weaken (fun _ g => g.symm))
      obtain ⟨_,⟨y,⟨⟨py,x,ix,nx⟩,cap⟩,rfl⟩,least⟩ :=
        O.least (P:=R) (by rintro z ⟨w,_,rfl⟩; exact real _ _) ⟨_,y,hy,rfl⟩ r
      have conflict : ∀ z, P x z → O.le (h v y) (h v z) → B y z := by
        intro z hz old
        exact ⟨x,v,ix,iv,cross x z y hz nx,fun s => O.lower s old⟩
      have gained : AtMost (fun z => P x z ∧ ¬P v z) b :=
        cap.weaken fun z hz => conflict z hz.1 (.inl (cross v y z py hz.2))
      refine (cap.union (bal x ix b gained)).weaken ?_
      intro z hz
      by_cases f : P x z
      · exact Or.inl (conflict z f (least _ ⟨z,hz,rfl⟩))
      · exact Or.inr ⟨hz.1.1,f⟩
    · exact T4.emptyBound fun y hy => a ⟨y,hy⟩
  refine (u.union q).weaken ?_
  intro y hy
  by_cases z : AtMost (B y) b
  · exact Or.inr ⟨hy,z⟩
  · exact Or.inl z

theorem liftCuts (O : AxisOrder S) (P : X → Y → Prop) (h : X → Y → F)
    (N : AtMost (fun _ : Y => True) (r*t)) (pt : 0<t)
    (real : ∀ x y, Real S (h x y))
    (cross : ∀ x y z, P x y → ¬P x z → O.lt (h x y) (h x z))
    (pairs : Cut (cmp O h) j (t*b)) :
    Cut P (j*(r+1)) (4*(b+t)) := by
  obtain ⟨c,g⟩ := pairs
  obtain ⟨f,k⟩ := bins P N pt
  let code := fun x => pair (c x) (f x)
  refine ⟨code,?_⟩
  intro i
  by_cases a : ∃ v, code v=i
  · obtain ⟨v,rfl⟩ := a
    let I := fun x => code x = code v
    have ax : ∀ x, I x → c x=c v ∧ f x=f v := fun _ e => pair_inj e
    have u : AtMost (changes I (cmp O h)) (t*b) := by
      refine (g (c v)).weaken ?_
      rintro y ⟨x,z,hx,hz,b,d⟩
      exact ⟨x,z,(ax _ hx).1,(ax _ hz).1,b,d⟩
    have lo := losses O I P h N real cross u v rfl (fun x w => k v x (ax x w).2.symm)
    let Q := fun x y => ¬P x y
    have hi : AtMost (loses I Q v) (t+(b+(b+t))) := by
      apply losses (reverse O) I Q h N real _ _ v rfl
      · intro x hx m z
        have e : AtMost (fun y => P v y ∧ ¬P x y) m :=
          z.weaken fun _ a => ⟨a.2,fun t => t a.1⟩
        exact (k x v (ax x hx).2 m e).weaken fun _ a => ⟨Classical.byContradiction a.2,a.1⟩
      · intro x y z a d
        exact cross x z y (Classical.byContradiction d) a
      · exact AtMost.pull Prod.swap (fun _ _ e => congrArg Prod.swap e) (fun _ w => w) u
    refine ((lo.union hi).increase (by omega : _ ≤ 4*(b+t))).weaken ?_
    rintro y ⟨x,z,hx,hz,b,d⟩
    by_cases t : P v y
    · exact .inl ⟨t,z,hz,d⟩
    · exact .inr ⟨t,x,hx,fun w => w b⟩
  · exact T4.emptyBound fun _ h => a ⟨_,h.choose_spec.choose_spec.1⟩

end UnitCircleNetwork.Cutting

/- Induction on separator rank. The projected predicates compare two column
heights, so the inductive hypothesis uses the same rank for all pairs. -/
namespace UnitCircleNetwork.Cutting
open Lean.Grind Chords T4.QE.Grid
variable {F : Type} [Field F] {S : RealSlice F}
  {X Y Z : Type} {d t r j b k m : Nat} {u : X → Y → F}

def Rank (A : F → Prop) : Nat → (X → Y → F) → Prop
  | 0, v => ∀ x y, v x y=0
  | d+1, v => ∃ (p : X → F) (q : Y → F) (w : X → Y → F),
      (∀ x, A (p x)) ∧ (∀ y, A (q y)) ∧ Rank A d w ∧ ∀ x y, v x y=p x*q y+w x y

theorem Rank.real (v : Rank (Real S) d u) : ∀ x y, Real S (u x y) := by
  induction d generalizing u with
  | zero =>
    rw [Rank] at v
    intro x y
    rw [v]; exact starZero S
  | succ d ih =>
    rw [Rank] at v
    obtain ⟨p,q,w,a,b,z,e⟩ := v
    intro x y
    rw [e]; exact ((a _).mul (b _)).add (ih z x y)

theorem Rank.mix (v : Rank (Real S) d u) (f g : Z → Y) (a b : Z → F)
    (ha : ∀ z, Real S (a z)) (hb : ∀ z, Real S (b z)) :
    Rank (Real S) d (fun x z => a z*u x (f z) - b z*u x (g z)) := by
  induction d generalizing u with
  | zero =>
    rw [Rank] at v ⊢
    intro x z; rw [v,v]; grind
  | succ d ih =>
    rw [Rank] at v ⊢
    obtain ⟨p,q,w,e,c,j,l⟩ := v
    refine ⟨p,fun z => a z*q (f z) - b z*q (g z),_,e,
      fun z => ((ha z).mul (c _)).sub ((hb z).mul (c _)),ih j,?_⟩
    intro x z
    rw [l,l]
    grind

theorem invR {x : F} (w : Real S x) : Real S x⁻¹ := by
  by_cases n : x=0
  · rw [n,Field.inv_zero]; exact starZero S
  have e := congrArg S.star (show x*x⁻¹=1 by grind)
  rw [S.mul,w,Line.starOne] at e
  unfold Real
  grind

def columns : Nat → Nat
  | 0 => 0
  | d+1 => columns d + 2*(4*(columns d+1))

def cells : Nat → Nat
  | 0 => 0
  | d+1 => cells d + 2*(2*cells d+1)

theorem high (O : AxisOrder S) (h : X → Y → F)
    (n : AtMost (fun _ : Y => True) (r*t)) (pt : 0<t)
    (real : ∀ x y, Real S (h x y)) (g : X → F) (rg : ∀ x, Real S (g x))
    (pairs : Cut (cmp O h) j (t*b)) :
    Cut (fun x y => O.lt (h x y) (g x)) (j*(r+1)) (4*(b+t)) := by
  apply liftCuts O _ h n pt real _ pairs
  intro x y z a u
  exact O.lt_le a (by
    rcases O.total (real x z) (rg x) with e|e|e
    · exact False.elim (u e)
    · exact Or.inr e.symm
    · exact Or.inl e)

theorem positive [IsCharP F 0] (D : Split S) (v : Rank (Real S) d u)
    (n : AtMost (fun _ : Y => True) (r*t)) (pt : 0<t) :
    Cut (fun x y => Pos S (u x y)) ((r+1)^cells d) (columns d*t) := by
  induction d generalizing X Y u r t with
  | zero =>
    rw [Rank] at v
    simp only [cells,columns,Nat.pow_zero,Nat.zero_mul]
    refine ⟨fun _ => 0,fun i => T4.emptyBound ?_⟩
    rintro y ⟨x,z,_,_,e,_⟩
    exact e.nz (v x y)
  | succ d ih =>
    rw [Rank] at v
    obtain ⟨p,q,w,a,b,z,e⟩ := v
    let N := fun y => 0-(q y)⁻¹
    have rn : ∀ y, Real S (N y) := fun y =>
      Real.sub (show Real S 0 from starZero S) (invR (b _))
    let h := fun x y => N y * w x y
    have rh : ∀ x y, Real S (h x y) := fun x y => (rn y).mul (z.real x y)
    have two : AtMost (fun _ : Y × Y => True) (r^2*(t*t)) := by
      rw [show r^2*(t*t)=(r*t)*(r*t) by rw [Nat.pow_two]; ac_rfl]
      exact (T4.rows (Q:=fun _ _ => True) n (fun _ _ => n)).weaken fun _ _ => ⟨trivial,trivial⟩
    let J := (r+1)^(2*cells d)
    let B := columns d*t
    have jj : (r^2+1)^cells d ≤ J := by
      unfold J
      rw [Nat.pow_mul,Nat.pow_two (r+1),Nat.pow_two]
      exact Nat.pow_le_pow_left (by rw [Nat.succ_mul,Nat.mul_succ]; omega) _
    have pp : Cut (cmp D.axis h) J (t*B) := by
      have g := z.mix Prod.snd Prod.fst (fun y => N y.2) (fun y => N y.1)
        (fun _ => rn _) (fun _ => rn _)
      exact (ih g two (Nat.mul_pos pt pt)).loosen jj (by unfold B; exact Nat.le_of_eq (by ac_rfl))
    have qq : Cut (cmp (reverse D.axis) h) J (t*B) := by
      have g := z.mix Prod.fst Prod.snd (fun y => N y.1) (fun y => N y.2)
        (fun _ => rn _) (fun _ => rn _)
      exact (ih g two (Nat.mul_pos pt pt)).loosen jj (by unfold B; exact Nat.le_of_eq (by ac_rfl))
    have U := high D.axis h n pt rh p a pp
    have L := high (reverse D.axis) h n pt rh p a qq
    let W := fun x y => (Pos S (q y) → D.axis.lt (h x y) (p x)) ∧
       (Pos S (0-q y) → D.axis.lt (p x) (h x y))
    have g := U.combine L (W:=W) (fun _ _ _ h₁ h₂ w =>
      ⟨fun e => h₁.mp (w.1 e), fun e => h₂.mp (w.2 e)⟩)
    have T := (ih z n pt).combine g (W:=fun x y => Pos S (u x y))
    have k : ∀ x y, q y≠0 → (Pos S (u x y) ↔ W x y) := by
      intro x y y0
      rw [e]
      constructor
      · intro e
        refine ⟨fun a => a.down ?_, fun a => a.down ?_⟩
        · change Pos S (q y * (p x-(0-(q y)⁻¹)*w x y))
          rwa [show q y*(p x-(0-(q y)⁻¹)*w x y)=p x*q y+w x y by grind]
        · change Pos S ((0-q y)*((0-(q y)⁻¹)*w x y-p x))
          rwa [show (0-q y)*((0-(q y)⁻¹)*w x y-p x)=p x*q y+w x y by grind]
      · intro g
        rcases D.sign (b y) y0 with a|a
        · have f : Pos S (q y * (p x-(0-(q y)⁻¹)*w x y)) := a.mul (g.1 a)
          rwa [show q y*(p x-(0-(q y)⁻¹)*w x y)=p x*q y+w x y by grind] at f
        · have f : Pos S ((0-q y)*((0-(q y)⁻¹)*w x y-p x)) := a.mul (g.2 a)
          rwa [show (0-q y)*((0-(q y)⁻¹)*w x y-p x)=p x*q y+w x y by grind] at f
    refine (T ?_).loosen ?_ ?_
    · intro x x' y a g
      by_cases ny : q y=0
      · rw [e,e,ny,show p x*0=0 by grind,show p x'*0=0 by grind,
          show 0+w x y=w x y by grind,show 0+w x' y=w x' y by grind]
        exact a.mp
      · exact fun f => (k x' y ny).mpr (g.mp ((k x y ny).mp f))
    · unfold J
      rw [cells,Nat.pow_add,Nat.mul_comm 2 (2*cells d+1),Nat.pow_mul (r+1) (2*cells d+1) 2,
        Nat.pow_two,Nat.pow_succ (r+1) (2*cells d)]
      exact Nat.le_refl _
    · unfold B
      rw [columns,Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc 4,Nat.add_mul,Nat.one_mul]
      omega

end UnitCircleNetwork.Cutting
/- Complex equality tests use twice the real and twice the imaginary trace. -/
namespace UnitCircleNetwork.Cutting
open Lean.Grind Chords T4.QE.Grid
variable {F : Type} [Field F] {S : RealSlice F}
  {X Y Z : Type} {d t r j b k m : Nat} {u : X → Y → F}

abbrev Factors (d : Nat) (u : X → Y → F) := Rank (fun _ => True) d u

theorem scale (v : Factors d u) (c : F) : Factors d (fun x y => c*u x y) := by
  induction d generalizing u with
  | zero =>
    unfold Factors at *
    rw [Rank] at v ⊢
    intro x y; rw [v]; grind
  | succ d ih =>
    unfold Factors at v ⊢
    rw [Rank] at v ⊢
    obtain ⟨p,q,w,_,_,z,e⟩ := v
    refine ⟨fun x => c*p x,q,_,fun _ => trivial,fun _ => trivial,ih z,?_⟩
    intro x y; rw [e]; grind

def tr (S : RealSlice F) (v : F) := v+S.star v
def skew (S : RealSlice F) (i v : F) := i*(v-S.star v)
def dbl (S : RealSlice F) (c v : F) := tr S (c*v) + tr S (c*v)

theorem realPart (v : Factors d u) {i : F} (ii : i*i=0-1) (si : S.star i=0-i) :
    Rank (Real S) (d*2) (fun x y => dbl S 1 (u x y)) := by
  have a : ∀ x, Real S (tr S x) := by
    intro x; unfold Real tr; rw [starAdd,S.twice]; grind
  have b : ∀ x, Real S (skew S i x) := by
    intro x; unfold Real skew; rw [S.mul,S.sub,S.twice,si]; grind
  induction d generalizing u with
  | zero =>
    unfold Factors at v
    rw [Rank] at v
    rw [Nat.zero_mul,Rank]
    intro x y
    unfold dbl tr
    rw [v,show (1:F)*0=0 by grind,starZero]; grind
  | succ d ih =>
    unfold Factors at v
    rw [Rank] at v
    obtain ⟨p,q,w,_,_,z,e⟩ := v
    rw [Nat.succ_mul,Rank]
    let U := fun x y => skew S i (p x)*(0-skew S i (q y)) + dbl S 1 (w x y)
    refine ⟨fun x => tr S (p x),fun y => tr S (q y),U,fun _ => a _,fun _ => a _,?_,?_⟩
    · rw [Rank]
      exact ⟨fun x => skew S i (p x),fun y => 0-skew S i (q y),_,fun _ => b _,
        fun _ => Real.sub (show Real S 0 from starZero S) (b _),ih z,fun _ _ => rfl⟩
    · intro x y
      unfold U dbl tr skew
      rw [e,show (1:F)*(p x*q y+w x y)=p x*q y+w x y by grind,
          show (1:F)*w x y=w x y by grind,starAdd,S.mul]
      grind

theorem zeroReal [IsCharP F 0] (D : Split S) (v : Rank (Real S) d u)
    (n : AtMost (fun _ : Y => True) (r*t)) (pt : 0<t) :
    Cut (fun x y => u x y=0) ((r+1)^(cells d+cells d)) ((columns d+columns d)*t) := by
  have z := positive D v n pt
  have w := positive D (v.mix id id (fun _ => 0) (fun _ => 1)
    (fun _ => starZero S) (fun _ => Line.starOne S)) n pt
  rw [Nat.pow_add,Nat.add_mul]
  refine z.combine w ?_
  intro x x' y h e a
  apply Classical.byContradiction
  intro no
  rcases D.sign (v.real _ _) no with p|p
  · exact (h.mpr p).nz a
  · simp only [id] at e
    rw [a,show (0:F)*0-1*0=0 by grind,
        show 0*u x' y-1*u x' y=0-u x' y by grind] at e
    exact (e.mpr p).nz rfl

def exponent (d : Nat) := (cells (d*2)+cells (d*2))+(cells (d*2)+cells (d*2))
def fee (d : Nat) := (columns (d*2)+columns (d*2))+(columns (d*2)+columns (d*2))

theorem zeroCut [IsCharP F 0] (D : Split S) (v : Factors d u)
    (n : AtMost (fun _ : Y => True) (r*t)) (pt : 0<t) :
    Cut (fun x y => u x y=0) ((r+1)^exponent d) (fee d*t) := by
  obtain ⟨i,si,ii⟩ := D.imaginary
  have a := zeroReal D (realPart v ii si) n pt
  have c := zeroReal D (realPart (scale v i) ii si) n pt
  unfold exponent fee
  rw [Nat.pow_add,Nat.add_mul]
  refine a.combine c ?_
  intro x x' y e f g
  unfold dbl tr at *
  rw [g,show (1:F)*0=0 by grind,starZero] at e
  rw [g,show i*0=0 by grind,show (1:F)*0=0 by grind,starZero] at f
  have h := e.mp (by grind)
  have k := f.mp (by grind)
  rw [show 1*u x' y=u x' y by grind] at h
  rw [show 1*(i*u x' y)=i*u x' y by grind,S.mul,si] at k
  grind

end UnitCircleNetwork.Cutting

/- Rank constructors, including the full Plane family without a chosen parameterization. -/
namespace UnitCircleNetwork.Cutting
open Lean.Grind Chords T4
variable {F : Type} [Field F] {S : RealSlice F}
  {X Y Z : Type} {d t r j b k m : Nat} {u v : X → Y → F}

theorem Factors.congr (a : Factors d u) (e : ∀ x y, v x y=u x y) : Factors d v :=
  (show v=u from funext fun x => funext (e x)).symm ▸ a

theorem Factors.zero (u : X → Y → F) (e : ∀ x y, u x y=0) : Factors 0 u := by
  unfold Factors; rw [Rank]; exact e

theorem Factors.succ (a : Factors d u) (p : X → F) (q : Y → F)
    (e : ∀ x y, v x y=p x*q y+u x y) : Factors (d+1) v := by
  unfold Factors; rw [Rank]; exact ⟨p,q,u,fun _ => trivial,fun _ => trivial,a,e⟩

theorem Factors.single (p : X → F) (q : Y → F) : Factors 1 (fun x y => p x*q y) :=
  (Factors.zero (fun _ _ => 0) fun _ _ => rfl).succ p q (by intro; intro; grind)

theorem Factors.add (a : Factors d u) (c : Factors k v) :
    Factors (k+d) (fun x y => u x y + v x y) := by
  induction d generalizing u with
  | zero =>
    unfold Factors at a; rw [Rank] at a
    exact c.congr (by intro; intro; rw [a]; grind)
  | succ d ih =>
    unfold Factors at a; rw [Rank] at a
    obtain ⟨p,q,w,_,_,z,e⟩ := a
    exact (ih z).succ p q (by intro; intro; rw [e]; grind)

theorem Factors.weight (a : Factors d u) (p : X → F) (q : Y → F) :
    Factors d (fun x y => (p x*q y)*u x y) := by
  induction d generalizing u with
  | zero =>
    unfold Factors at a; rw [Rank] at a
    exact Factors.zero _ (by intro; intro; rw [a]; grind)
  | succ d ih =>
    unfold Factors at a; rw [Rank] at a
    obtain ⟨f,g,w,_,_,z,e⟩ := a
    exact (ih z).succ (fun x => p x*f x) (fun y => q y*g y)
      (by intro; intro; rw [e]; grind)

theorem Factors.mul (a : Factors d u) (c : Factors k v) :
    Factors (d*k) (fun x y => u x y * v x y) := by
  induction d generalizing u with
  | zero =>
    unfold Factors at a; rw [Rank] at a
    rw [Nat.zero_mul]
    exact Factors.zero _ (by intro; intro; rw [a]; grind)
  | succ d ih =>
    unfold Factors at a; rw [Rank] at a
    obtain ⟨p,q,w,_,_,z,e⟩ := a
    rw [Nat.succ_mul]
    exact ((c.weight p q).add (ih z)).congr (by intro; intro; rw [e]; grind)

def dot : (d : Nat) → (Fin d → F) → (Fin d → F) → F
  | 0, _, _ => 0
  | d+1, f, g => f 0*g 0+dot d (fun i => f i.succ) (fun i => g i.succ)

theorem dotRank (f : X → Fin d → F) (g : Y → Fin d → F) :
    Factors d (fun x y => dot d (f x) (g y)) := by
  induction d with
  | zero => exact Factors.zero _ (by intros; rfl)
  | succ d ih =>
    exact (ih (fun x i => f x i.succ) (fun y i => g y i.succ)).succ
      (fun x => f x 0) (fun y => g y 0) (by intros; rfl)

theorem width {P : X → F → F} (dP : ∀ x, Deg d (P x)) (f : Y → F) :
    Factors (d+1) (fun x y => P x (f y)) := by
  induction d generalizing P with
  | zero =>
    exact (Factors.single (fun x => P x 0) (fun _ => 1)).congr (by
      intro x y
      have h := dP x
      rw [Deg] at h
      rw [h (f y) 0]; grind)
  | succ d ih =>
    have e : ∀ x, ∃ g, Deg d g ∧ ∀ y, P x y - P x 0 = (y-0)*g y := fun x => dP x 0
    let G := fun x => Classical.choose (e x)
    have w : ∀ x, Deg d (G x) := fun x => (Classical.choose_spec (e x)).1
    refine ((ih w).weight (fun _ => 1) f).succ (fun x => P x 0) (fun _ => 1) ?_
    intro x y
    have t : P x (f y) - P x 0 = (f y-0)*G x (f y) :=
      (Classical.choose_spec (e x)).2 _
    grind

theorem boxRank (inf : Unbounded F) {A : F → Prop} (a : AtMost A j)
    {P : X → Pt F → F} (p : ∀ x y, Deg d (fun z => P x (z,y)))
    (q : ∀ x z, ¬A z → Deg k (fun y => P x (z,y))) (f : Y → Pt F) :
    Factors ((d+1)*(k+1)) (fun x y => P x (f y)) := by
  have nz : ∃ z, ¬A z := by
    apply Classical.byContradiction
    intro no
    exact inf _ (a.weaken fun x _ => Classical.byContradiction fun e => no ⟨x,e⟩)
  induction d generalizing P A j with
  | zero =>
    obtain ⟨z,t⟩ := nz
    rw [Nat.one_mul]
    exact (width (fun x => q x z t) (fun y => (f y).2)).congr (by
      intro x y
      have v := p x (f y).2
      rw [Deg] at v
      exact v (f y).1 z)
  | succ d ih =>
    obtain ⟨z,t⟩ := nz
    have ex : ∀ x y, ∃ g, Deg d g ∧ ∀ b, P x (b,y)-P x (z,y)=(b-z)*g b :=
      fun x y => p x y z
    let G := fun x (w : Pt F) => Classical.choose (ex x w.2) w.1
    have l : ∀ x y, Deg d (fun b => G x (b,y)) :=
      fun x y => (Classical.choose_spec (ex x y)).1
    have e : ∀ x y b, P x (b,y)-P x (z,y)=(b-z)*G x (b,y) :=
      fun x y => (Classical.choose_spec (ex x y)).2
    have b := a.union (T4.single z)
    have w : ∀ x u, ¬(A u ∨ u=z) → Deg k (fun y => G x (u,y)) := by
      intro x u s
      have neq : u≠z := fun e => s (.inr e)
      have h := ((q x u (fun e => s (.inl e))).add ((q x z t).scalar (0-1))).scalar ((u-z)⁻¹)
      have eq : (fun y => G x (u,y)) =
          (fun y => (u-z)⁻¹*(P x (u,y)+(0-1)*P x (z,y))) := by
        funext y
        have := e x y u
        grind
      rwa [eq]
    have bz : ∃ u, ¬(A u ∨ u=z) := by
      apply Classical.byContradiction
      intro no
      exact inf _ (b.weaken fun x _ => Classical.byContradiction fun e => no ⟨x,e⟩)
    have h := (ih b l w bz).weight (fun _ => 1) (fun y => (f y).1-z)
    rw [Nat.succ_mul]
    refine ((width (fun x => q x z t) (fun y => (f y).2)).add h).congr ?_
    intro x y
    have v := e x (f y).2 (f y).1
    change P x (f y)-P x (z,(f y).2)=((f y).1-z)*G x (f y) at v
    grind

theorem planeRank (inf : Unbounded F) {P : X → Pt F → F}
    (p : ∀ x, Plane d (P x)) (f : Y → Pt F) :
    Factors ((d+1)*(d+1)) (fun x y => P x (f y)) :=
  boxRank inf (T4.emptyBound (N:=0) (P:=fun _ => False) (fun _ s => s))
    (fun x y => (p x).horizontal y) (fun x z _ => (p x).vertical z) f

end UnitCircleNetwork.Cutting
/- The algebra of finite-rank functions supports the existing scalar QE.
The output constants are uniform over all finite submatrices. -/
namespace UnitCircleNetwork.Cutting
open Lean.Grind Chords T4
variable {F : Type} [Field F] {S : RealSlice F} {X Y I J : Type}
  {d t r j b k m : Nat} {u : X → Y → F}

theorem Factors.pull (a : Factors d u) (p : I → X) (q : J → Y) :
    Factors d (fun i j => u (p i) (q j)) := by
  induction d generalizing u with
  | zero =>
    unfold Factors at a; rw [Rank] at a
    exact Factors.zero _ (fun _ _ => a _ _)
  | succ d ih =>
    unfold Factors at a; rw [Rank] at a
    obtain ⟨f,g,w,_,_,z,e⟩ := a
    exact (ih z).succ (fun x => f (p x)) (fun y => g (q y)) (fun _ _ => e _ _)

def algebra (X Y F : Type) [Field F] : QE.Algebra (X × Y) F where
  mem := fun v => ∃ d, Factors d (fun x y => v (x,y))
  const := fun c => ⟨1,(Factors.single (fun _ => c) (fun _ => 1)).congr (by intros; grind)⟩
  add := by
    rintro _ _ ⟨_,a⟩ ⟨_,b⟩
    exact ⟨_,a.add b⟩
  mul := by
    rintro _ _ ⟨_,a⟩ ⟨_,b⟩
    exact ⟨_,a.mul b⟩

theorem left (f : X → F) : (algebra X Y F).mem (fun x => f x.1) :=
  ⟨1,(Factors.single f (fun _ => 1)).congr (by intros; grind)⟩

theorem right (g : Y → F) : (algebra X Y F).mem (fun x => g x.2) :=
  ⟨1,(Factors.single (fun _ => 1) g).congr (by intros; grind)⟩

def Control (P : X × Y → Prop) :=
  ∃ e C : Nat, ∀ {I J : Type} (p : I → X) (q : J → Y) {r t : Nat},
    AtMost (fun _ : J => True) (r*t) → 0<t →
    Cut (fun i j => P (p i,q j)) ((r+1)^e) (C*t)

theorem Control.combine {P Q W : X × Y → Prop} (a : Control P) (d : Control Q)
    (c : ∀ x z y, (P (x,y) ↔ P (z,y)) → (Q (x,y) ↔ Q (z,y)) → W (x,y) → W (z,y)) :
    Control W := by
  obtain ⟨e,C,u⟩ := a
  obtain ⟨f,B,w⟩ := d
  refine ⟨e+f,C+B,?_⟩
  intro I J p q r t n s
  rw [Nat.pow_add,Nat.add_mul]
  exact (u p q n s).combine (w p q n s) (fun x z y => c _ _ _)

theorem Control.zero [IsCharP F 0] (D : QE.Grid.Split S) {f : X × Y → F}
    (v : (algebra X Y F).mem f) : Control (fun a => f a=0) := by
  obtain ⟨d,h⟩ := v
  exact ⟨exponent d,fee d,fun {_ _} p q {_ _} n s => zeroCut D (h.pull p q) n s⟩

theorem control [IsCharP F 0] (D : QE.Grid.Split S) {P : X × Y → Prop}
    (h : QE.Formula (algebra X Y F) P) : Control P := by
  induction h with
  | zero a => exact Control.zero D a
  | nz a =>
    have v := Control.zero D a
    exact v.combine v (fun _ _ _ e _ t u => t (e.mpr u))
  | both _ _ a b =>
    exact a.combine b (fun _ _ _ e f t => ⟨e.mp t.1,f.mp t.2⟩)
  | either _ _ a b =>
    exact a.combine b (fun _ _ _ e f t => t.imp e.mp f.mp)

theorem planeCuts [IsCharP F 0] (D : QE.Grid.Split S) (inf : Unbounded F)
    {P : X → Pt F → F} (p : ∀ x, Plane d (P x)) (q : Y → Pt F)
    (n : AtMost (fun _ : Y => True) (r*t)) (pt : 0<t) :
    Cut (fun x y => P x (q y)=0)
      ((r+1)^exponent ((d+1)*(d+1))) (fee ((d+1)*(d+1))*t) :=
  zeroCut D (planeRank inf p q) n pt

end UnitCircleNetwork.Cutting

/- Pair energy and Cauchy on a *subrelation* of a full cutting predicate. -/
namespace UnitCircleNetwork.Cutting
open T4
variable {X Y : Type} {m n c k b r t a I j w : Nat}
  {P E : X → Y → Prop} {Bad : X → X → Prop}

def incidences (P : X → Y → Prop) (z : X × Y) := P z.1 z.2
def repeats (P : X → Y → Prop) (z : X × X × Y) := P z.1 z.2.2 ∧ P z.2.1 z.2.2
def dense (P : X → Y → Prop) (Bad : X → X → Prop) (z : X × X × Y) :=
  z.1≠z.2.1 ∧ Bad z.1 z.2.1 ∧ repeats P z

structure Tail (P : X → Y → Prop) (Bad : X → X → Prop) (k b : Nat) : Prop where
  light : ∀ x y, x≠y → ¬Bad x y → AtMost (fun z => P x z ∧ P y z) k
  heavy : AtMost (dense P Bad) b

theorem Tail.subset (h : Tail P Bad k b) (s : ∀ x y, E x y → P x y) :
    Tail E Bad k b :=
  ⟨fun x z hn g => (h.light x z hn g).weaken fun _ a => ⟨s _ _ a.1,s _ _ a.2⟩,
   h.heavy.weaken fun _ a => ⟨a.1,a.2.1,s _ _ a.2.2.1,s _ _ a.2.2.2⟩⟩

theorem Tail.moment (h : Tail P Bad k b) {A : X → Prop}
    (R : AtMost A m) (s : ∀ x y, P x y → A x) (e : AtMost (incidences P) I) :
    AtMost (repeats P) (I + (m*(m*k) + b)) := by
  let on := fun z : X × X × Y => repeats P z ∧ z.1=z.2.1
  have D : AtMost on I := by
    obtain ⟨f,j⟩ := e
    refine ⟨fun z => f ⟨(z.val.1,z.val.2.2),z.property.1.1⟩,?_⟩
    intro x y hxy
    have eq : (x.val.1,x.val.2.2)=(y.val.1,y.val.2.2) := congrArg Subtype.val (j hxy)
    have a := congrArg Prod.fst eq
    have c := congrArg Prod.snd eq
    exact Subtype.ext (Prod.ext a (Prod.ext (x.property.2.symm.trans (a.trans y.property.2)) c))
  let L := fun x z y => P x y ∧ P z y ∧ x≠z ∧ ¬Bad x z
  have J : ∀ x z, AtMost (L x z) k := by
    intro x z
    by_cases a : x≠z ∧ ¬Bad x z
    · exact (h.light _ _ a.1 a.2).weaken fun _ p => ⟨p.1,p.2.1⟩
    · exact emptyBound fun _ p => a p.2.2
  have V := rows (Q:=fun x (z : X × Y) => A z.1 ∧ L x z.1 z.2)
    R (fun x _ => rows (Q:=L x) R (fun z _ => J x z))
  refine (D.union (V.union h.heavy)).weaken ?_
  rintro ⟨x,z,y⟩ ⟨u,v⟩
  by_cases a : x=z
  · exact .inl ⟨⟨u,v⟩,a⟩
  by_cases t : Bad x z
  · exact .inr (.inr ⟨a,t,u,v⟩)
  · exact .inr (.inl ⟨s _ _ u,s _ _ v,u,v,a,t⟩)

theorem moment {B : Y → Prop} (C : AtMost B n) (s : ∀ x y, P x y → B y)
    (a : AtMost (repeats P) k) (l : List (X × Y))
    (hl : l.Nodup) (m : ∀ z, z∈l → incidences P z) :
    l.length^2 ≤ n*k := by
  obtain ⟨f,i⟩ := C
  let W := {z // z ∈ l}
  let key := fun w : W => f ⟨w.val.2,s _ _ (m w.val w.property)⟩
  have d : l.attach.Nodup := by
    have p : (l.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
    exact List.Pairwise.imp (fun h e => h (congrArg Subtype.val e)) (List.pairwise_map.mp p)
  obtain ⟨V,nd,eq,cs⟩ := Counting.collisions key _ d
  rw [List.length_attach] at cs
  have same : ∀ w, w∈V → w.1.val.2=w.2.val.2 := fun w h =>
    congrArg Subtype.val (i (eq w h))
  let code := fun z : W × W => (z.1.val.1,z.2.val.1,z.1.val.2)
  have ok : ∀ z, z∈V → repeats P (code z) := by
    intro z g
    exact ⟨m _ z.1.property, (same z g).symm ▸
      (show P z.2.val.1 z.2.val.2 from m _ z.2.property)⟩
  obtain ⟨F,hF⟩ := a
  have v : AtMost (fun w => w∈V) k := by
    refine ⟨fun z => F ⟨_,ok _ z.property⟩,?_⟩
    intro x y e
    have j : code x.val=code y.val := congrArg Subtype.val (hF e)
    have b : x.val.1.val.2 = y.val.1.val.2 := congrArg (fun a => a.2.2) j
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (Prod.ext (congrArg (@Prod.fst X (X×Y)) j) b))
      (Subtype.ext (Prod.ext (congrArg (fun a => a.2.1) j)
        ((same _ x.property).symm.trans (b.trans (same _ y.property)))))
  exact Nat.le_trans cs (Nat.mul_le_mul_left _ (v.list V nd fun _ h => h))

theorem quadratic {x a b : Nat} (e : x^2 ≤ a*x + b^2) : x ≤ a+b := by
  by_cases h : x ≤ a+b
  · exact h
  have k := Nat.lt_of_not_ge h
  have h₁ := Nat.mul_lt_mul_of_pos_right k (by omega : 0<x)
  have h₂ := Nat.mul_le_mul_left b (show b≤x by omega)
  rw [Nat.pow_two,Nat.pow_two] at e
  rw [Nat.add_mul] at h₁
  omega

theorem Tail.entries (h : Tail P Bad k b)
    {A : X → Prop} {B : Y → Prop} (R : AtMost A m) (C : AtMost B n)
    (s : ∀ x y, P x y → A x) (v : ∀ x y, P x y → B y)
    (ak : n*k ≤ a^2) (wb : n*b ≤ w^2) :
    AtMost (incidences P) (n+(a*m+w)) := by
  have f : AtMost (incidences P) (m*n) :=
    (rows (Q:=fun _ => B) R (fun _ _ => C)).weaken fun _ e => ⟨s _ _ e,v _ _ e⟩
  obtain ⟨I,p⟩ := qty f
  obtain ⟨l,nd,u,eq⟩ := p.2
  have z := Cutting.moment C v (h.moment R s p.1) l nd u
  rw [eq,Nat.mul_add,Nat.mul_add] at z
  apply p.1.increase
  apply quadratic
  refine Nat.le_trans z (Nat.add_le_add_left ?_ _)
  calc
    _ = (n*k)*(m*m)+n*b := by rw [show n*(m*(m*k))=n*k*(m*m) by ac_rfl]
    _ ≤ a^2*(m*m)+w^2 := Nat.add_le_add (Nat.mul_le_mul_right _ ak) wb
    _ ≤ _ := by
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
      have l : a*a*(m*m)=a*m*(a*m) := by ac_rfl
      omega

end UnitCircleNetwork.Cutting
/- Costs affine in the block size are summed without multiplying the row term
by the number of blocks. Full columns use either a light row pair or the tail. -/
namespace UnitCircleNetwork.Cutting
open T4
variable {X Y : Type} {m n c k b r t a I j w : Nat}
  {P E : X → Y → Prop} {Bad : X → X → Prop}

theorem bill (f : X → Fin j) (R : AtMost (fun _ : X => True) m)
    (per : ∀ i q, AtMost (fun x => f x=i) q →
      AtMost (fun z : X × Y => f z.1=i ∧ incidences P z) (a*q+b)) :
    AtMost (incidences P) (a*m+j*b) := by
  let pay := fun (l : List (Fin j)) z => f z.1∈l ∧ incidences P z
  have aux : ∀ (l : List (Fin j)), l.Nodup → ∀ m, AtMost (fun x => f x∈l) m →
      AtMost (pay l) (a*m+l.length*b) := by
    intro l
    induction l with
    | nil => exact fun _ _ _ => emptyBound fun _ p => List.not_mem_nil p.1
    | cons i l ih =>
      intro hl m p
      obtain ⟨ni,nd⟩ := List.nodup_cons.mp hl
      obtain ⟨q,e⟩ := qty (p.weaken (P:=fun x => f x=i) (fun _ e => List.mem_cons.mpr (.inl e)))
      have u : AtMost (fun x => f x∈l) (m-q) := by
        have m' : AtMost (fun x => f x=i ∨ f x∈l) m :=
          p.weaken fun _ h => List.mem_cons.mpr h
        exact (e.plus m').weaken fun _ h => ⟨h,fun e => ni (e ▸ h)⟩
      refine (((per i q e.1).union (ih nd _ u)).increase ?_).weaken ?_
      rotate_left
      · intro z h
        exact (List.mem_cons.mp h.1).elim (fun v => .inl ⟨v,h.2⟩) (fun v => .inr ⟨v,h.2⟩)
      · have qm := e.le (p.weaken fun _ e => List.mem_cons.mpr (.inl e))
        rw [List.length_cons,Nat.succ_mul]
        have f := Nat.mul_sub a m q
        have g := Nat.mul_le_mul_left a qm
        omega
  have g := aux (List.finRange j) (List.nodup_finRange j) m (R.weaken fun _ _ => trivial)
  rw [List.length_finRange] at g
  exact g.weaken fun _ h => ⟨List.mem_finRange _,h⟩

theorem fullBill (h : Tail P Bad k b) {A : X → Prop}
    (R : AtMost A m) (C : AtMost (fun _ : Y => True) n)
    (k0 : k ≤ a) (wb : n*b ≤ w^2) :
    AtMost (fun z : X × Y => A z.1 ∧ ∀ x, A x → P x z.2) (n+(a*m+w)) := by
  let Q := fun y => ∀ x, A x → P x y
  by_cases u : AtMost Q k
  · have l : m*k ≤ n+(a*m+w) := by
      have e := Nat.mul_le_mul_right m k0
      rw [Nat.mul_comm m k]; omega
    exact (rows (Q:=fun _ => Q) R (fun _ _ => u)).increase l
  · let E := fun x y => A x ∧ Q y
    have every : ∀ x y, E x y → P x y := fun _ _ h => h.2 _ h.1
    have f : Tail E Bad 0 b := by
      refine ⟨?_,(h.subset every).heavy⟩
      intro x z nz t
      apply emptyBound
      rintro y ⟨⟨l,_⟩,g,_⟩
      exact u ((h.light x z nz t).weaken fun _ e => ⟨e _ l,e _ g⟩)
    exact f.entries R C (fun _ _ e => e.1) (fun _ _ _ => trivial) (by simp) wb

theorem count (h : Tail P Bad k b) (g : Cut P j t)
    (R : AtMost (fun _ : X => True) m) (C : AtMost (fun _ : Y => True) n)
    (k0 : k ≤ a) (ak : t*k ≤ a^2) (wb : n*b ≤ w^2) :
    AtMost (incidences P) ((2*a)*m+j*(2*(n+w))) := by
  obtain ⟨f,c⟩ := g
  apply bill f R
  intro i q p
  let A := fun x => f x=i
  let T := changes A P
  let V := fun x y => A x ∧ T y ∧ P x y
  have u : AtMost T (min t n) := by
    by_cases e : t≤n
    · rw [Nat.min_eq_left e]; exact c i
    · rw [Nat.min_eq_right (Nat.le_of_not_ge e)]; exact C.weaken fun _ _ => trivial
  have z := h.subset (E:=V) (fun _ _ e => e.2.2)
  have a' := Nat.le_trans (Nat.mul_le_mul_right k (Nat.min_le_left t n)) ak
  have w' := Nat.le_trans (Nat.mul_le_mul_right b (Nat.min_le_right t n)) wb
  have k := z.entries p u (fun _ _ t => t.1) (fun _ _ t => t.2.1) a' w'
  refine ((k.union (fullBill h p C k0 wb)).increase ?_).weaken ?_
  rotate_left
  · rintro ⟨x,y⟩ ⟨l,e⟩
    by_cases d : ∀ z, A z → P z y
    · exact .inr ⟨l,d⟩
    · left
      have r : ∃ z, A z ∧ ¬P z y :=
        Classical.byContradiction fun no => d fun z g =>
          Classical.byContradiction fun t => no ⟨z,g,t⟩
      obtain ⟨z,w,t⟩ := r
      exact ⟨l,⟨x,z,l,w,e,t⟩,e⟩
  · rw [Nat.mul_assoc]
    omega

end UnitCircleNetwork.Cutting

/- Explicit rich-row form. The first term improves the square root by a
fixed power; the second may cost an arbitrarily small power. -/
namespace UnitCircleNetwork.Cutting
open T4
variable {X Y : Type} {m n k b r t a j w e C p : Nat}
  {P : X → Y → Prop} {Bad : X → X → Prop}

def Regular (P : X → Y → Prop) (e C : Nat) :=
  ∀ r t : Nat, AtMost (fun _ : Y => True) (r*t) → 0<t →
    Cut P ((r+1)^e) (C*t)

theorem simple (h : ∀ x z, x≠z → AtMost (fun y => P x y ∧ P z y) k) :
    Tail P (fun _ _ => False) k 0 :=
  ⟨fun x z u _ => h x z u,emptyBound fun _ u => u.2.1⟩

theorem rounded (n : Nat) (hp : 0<p) (pn : p≤n) :
    ∃ t, 0<t ∧ n ≤ p*t ∧ t*p ≤ 2*n := by
  refine ⟨n/p+1,Nat.succ_pos _,?_,?_⟩
  · rw [Nat.mul_comm p,Nat.succ_mul]
    exact Nat.le_of_lt (Nat.lt_div_mul_add hp)
  · rw [Nat.succ_mul]
    have := Nat.div_mul_le_self n p
    omega

theorem allowance (C k : Nat) (pt : 0<t) :
    ∃ a, k≤a ∧ (C*t)*k≤a^2 ∧ a^2 ≤ (4*(C*k+1+k)^2)*t := by
  obtain ⟨q,h,l,u⟩ := root_scale pt (by decide : 0<2)
  refine ⟨(C*k+1+k)* (2*q),?_,?_,?_⟩
  · have v : k ≤ C*k+1+k := by omega
    exact Nat.le_trans v (Nat.le_mul_of_pos_right _ (by omega))
  · rw [Nat.mul_pow,show C*t*k=C*k*t by ac_rfl]
    exact Nat.mul_le_mul (Nat.le_trans (by omega : C*k≤C*k+1+k) (Nat.le_pow (by decide))) (Nat.le_of_lt u)
  · rw [Nat.mul_pow,Nat.mul_pow,show (2:Nat)^2=4 by decide,←Nat.mul_assoc,
        Nat.mul_comm ((C*k+1+k)^2)]
    exact Nat.mul_le_mul_left _ l

theorem saved {a p n s m : Nat} (h : n ≤ (2*p)^s) (g : a*p ≤ m) :
    a^s*n ≤ (2*m)^s := by
  apply Nat.le_trans (Nat.mul_le_mul_left (a^s) h)
  rw [←Nat.mul_pow]
  exact Nat.pow_le_pow_left (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ g) _

def price (C k : Nat) := 4*(C*k+1+k)^2
def richExponent (e q : Nat) := e*q+1
def richPrice (e C k : Nat) := 2*(4*(price C k*2)) + 2^e*2

theorem rich {q : Nat} (h : ∀ x z, x≠z → AtMost (fun y => P x y ∧ P z y) k)
    (g : Regular P e C) (hn : 0<n) (R : AtMost (fun _ : X => True) m)
    (N : AtMost (fun _ : Y => True) n) :
    ∃ A B, AtMost (incidences P) (m*A+n*B) ∧
      (A^2)^richExponent e q*n ≤ richPrice e C k ^ richExponent e q*n^richExponent e q ∧
      B^q ≤ richPrice e C k ^ q*n := by
  let s := richExponent e q
  have hs : 0<s := Nat.succ_pos _
  obtain ⟨p,hp,pn,np⟩ := root_scale hn hs
  have p₀ := Nat.le_trans (Nat.le_pow hs) pn
  obtain ⟨t,pt,u,v⟩ := rounded n hp p₀
  obtain ⟨a,k0,ak,au⟩ := allowance C k pt
  have z := count (simple h) (g p t (N.increase u) pt) R N k0 ak (w:=0) (by simp)
  refine ⟨2*a,(p+1)^e*2,?_,?_,?_⟩
  · simpa only [Nat.add_zero,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using z
  · have f : (2*a)^2*p ≤ 4*(price C k*2)*n := by
      rw [Nat.mul_pow,show (2:Nat)^2=4 by decide,Nat.mul_assoc,Nat.mul_assoc]
      exact Nat.mul_le_mul_left 4 (Nat.le_trans (Nat.mul_le_mul_right p au)
        (by change price C k*t*p ≤ price C k*2*n
            rw [Nat.mul_assoc,Nat.mul_assoc];exact Nat.mul_le_mul_left _ v))
    apply Nat.le_trans (saved (Nat.le_of_lt np) f)
    rw [←Nat.mul_assoc,Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
  · have y : (p+1)^e*2 ≤ richPrice e C k * p^e := by
      apply Nat.le_trans (Nat.mul_le_mul_right 2
        (Nat.pow_le_pow_left (by omega : p+1 ≤ 2*p) e))
      rw [Nat.mul_pow,Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    apply Nat.le_trans (Nat.pow_le_pow_left y q)
    rw [Nat.mul_pow,←Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.pow_le_pow_right hp (show e*q≤s from Nat.le_succ _)) pn)

end UnitCircleNetwork.Cutting
/- Explicit loss transfer: the tail exponent u is multiplied by
2*(2e+1), where e is the number-of-cells exponent. -/
namespace UnitCircleNetwork.Cutting
open T4
variable {X Y : Type} {m n k b r t a j w e C p u V : Nat}
  {P : X → Y → Prop} {Bad : X → X → Prop}

def gainExp (e u : Nat) := (2*e+1)*2*u
def gainCoeff (e C k V : Nat) := 2*(2*(price C k*2) + 2^e*(2*(1+(V+1)*2)))

theorem pressure (pn : p^j ≤ n) (hp : 0<p)
    (bnd : b*(p^j)^2 ≤ V*n^4) :
    ∃ w, n^2*b ≤ w^2 ∧ (n^2+w)*p^j ≤ (1+(V+1)*2)*n^3 := by
  have h := Nat.le_trans pn (Nat.le_pow (by decide : 0<3))
  obtain ⟨w,_,a,c⟩ := rounded (n^3) (Nat.pow_pos hp) h
  refine ⟨(V+1)*w,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right (c:=(p^j)^2) _ (Nat.pow_pos (Nat.pow_pos hp))
    calc
      _ = n^2*(b*(p^j)^2) := by rw [Nat.mul_assoc]
      _ ≤ n^2*(V*n^4) := Nat.mul_le_mul_left _ bnd
      _ = V*(n^3)^2 := by
        rw [Nat.mul_left_comm,←Nat.pow_add,←Nat.pow_mul]
      _ ≤ (V+1)^2*(p^j*w)^2 :=
        Nat.mul_le_mul (Nat.le_trans (Nat.le_succ _) (Nat.le_pow (by decide))) (Nat.pow_le_pow_left a 2)
      _ = _ := by simp only [Nat.mul_pow]; ac_rfl
  · rw [Nat.add_mul,Nat.add_mul 1, Nat.one_mul]
    exact Nat.add_le_add (by rw [Nat.pow_succ n 2]; exact Nat.mul_le_mul_left _ pn)
      (by rw [Nat.mul_assoc,Nat.mul_assoc (V+1)]; exact Nat.mul_le_mul_left _ c)

theorem gain (h : Tail P Bad k b) (g : Regular P e C)
    (hn : 0<n) (R : AtMost (fun _ : X => True) (n^2)) (N : AtMost (fun _ : Y => True) (n^2))
    (pu : 0<u) (z : b^u*n ≤ V^u*(n^4)^u) :
    ∃ W, AtMost (incidences P) W ∧
      W^gainExp e u*n ≤ gainCoeff e C k V ^ gainExp e u * (n^3)^gainExp e u := by
  let j := 2*e+1
  let s := gainExp e u
  have pj : 0<j := Nat.succ_pos _
  have js : j≤s := Nat.le_trans (Nat.le_mul_of_pos_right j (by decide : 0<2))
    (Nat.le_mul_of_pos_right _ pu)
  have ps := Nat.lt_of_lt_of_le pj js
  obtain ⟨p,hp,pn,np⟩ := root_scale hn ps
  have hq := Nat.le_trans (Nat.pow_le_pow_right hp js) pn
  have l := Nat.le_trans (Nat.le_pow pj) hq
  have z' : b*(p^j)^2 ≤ V*n^4 := by
    apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt pu)).mp
    rw [Nat.mul_pow,Nat.mul_pow V,←Nat.pow_mul p,←Nat.pow_mul p]
    exact Nat.le_trans (Nat.mul_le_mul_left _ pn) z
  obtain ⟨w,wb,w'⟩ := pressure hq hp z'
  obtain ⟨t,pt,g₀,g₁⟩ := rounded (n^2) (Nat.pow_pos hp) (Nat.pow_le_pow_left l 2)
  obtain ⟨a,k0,ak,au⟩ := allowance C k pt
  have d := count h (g (p^2) t (N.increase g₀) pt) R N k0 ak wb
  have a0 : a*p ≤ (price C k*2)*n := by
    apply Strata.unsquare
    rw [Nat.mul_pow,Nat.mul_pow (price C k*2)]
    have t' : a^2 ≤ price C k*t := au
    refine Nat.le_trans (Nat.mul_le_mul_right _ t') ?_
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ g₁)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_pow (by decide))
  have a' : (2*a*n^2)*p ≤ (2*(price C k*2))*n^3 := by
    rw [show 2*a*n^2*p=2*(a*p)*n^2 by ac_rfl]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 a0))
    exact Nat.le_of_eq (by rw [Nat.pow_succ n 2]; ac_rfl)
  have q : (p^2+1)^e ≤ 2^e*p^(2*e) := by
    rw [Nat.pow_mul,←Nat.mul_pow]
    have := Nat.pow_pos (n:=2) hp
    exact Nat.pow_le_pow_left (by omega) _
  have q' : (p^2+1)^e*(2*(n^2+w))*p ≤ 2^e*(2*(1+(V+1)*2))*n^3 := by
    calc
      _ ≤ (2^e*p^(2*e))*(2*(n^2+w))*p :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ q)
      _ = 2^e*(2*((n^2+w)*p^j)) := by unfold j; rw [Nat.pow_succ p (2*e)]; ac_rfl
      _ ≤ 2^e*(2*((1+(V+1)*2)*n^3)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ w')
      _ = _ := by ac_rfl
  refine ⟨_,d,?_⟩
  have f := Nat.add_le_add a' q'
  rw [←Nat.add_mul,←Nat.add_mul] at f
  have i := saved (Nat.le_of_lt np) f
  rw [←Nat.mul_assoc 2 _ (n^3),Nat.mul_pow _ (n^3) s] at i
  exact i

end UnitCircleNetwork.Cutting
/- Public signatures. Both estimates are uniform in the row and column labels,
including when the row parameter already comprises a polynomial or certificate. -/
namespace UnitCircleNetwork.Cutting
open Lean.Grind Chords T4
variable {F : Type} [Field F] {S : RealSlice F}
  {X Y I J : Type} {m n k b d V u q : Nat}

def GoodCount (P : I → J → Prop) (n E C : Nat) :=
  ∃ W, AtMost (incidences P) W ∧ W^E*n ≤ C^E*(n^3)^E

theorem Control.gain {P : X × Y → Prop} (h : Control P)
    (k V : Nat) (pu : 0<u) : ∃ E C : Nat, 0<E ∧
      ∀ {I J : Type} (p : I → X) (q : J → Y) (Bad : I → I → Prop) {n b : Nat},
      0<n → AtMost (fun _ : I => True) (n^2) → AtMost (fun _ : J => True) (n^2) →
      Tail (fun i j => P (p i,q j)) Bad k b → b^u*n ≤ V^u*(n^4)^u →
      GoodCount (fun i j => P (p i,q j)) n E C := by
  obtain ⟨e,c,g⟩ := h
  refine ⟨gainExp e u,gainCoeff e c k V,Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by decide)) pu,?_⟩
  intro I J p q Bad n b hn A B l z
  exact Cutting.gain l (C:=c) (e:=e) (fun _ _ => g p q) hn A B pu z

def SparseCost (P : I → J → Prop) (n m q E C : Nat) :=
  ∃ A B, AtMost (incidences P) (m*A+n*B) ∧ (A^2)^E*n ≤ C^E*n^E ∧ B^q ≤ C^q*n

theorem richPlane [IsCharP F 0] (D : QE.Grid.Split S) (inf : Unbounded F)
    (d k q : Nat) : ∃ E C : Nat, 0<E ∧
      ∀ {I J : Type} (p : I → Pt F → F) (z : J → Pt F) {m n : Nat},
      0<n → AtMost (fun _ : I => True) m → AtMost (fun _ : J => True) n →
      (∀ i, Plane d (p i)) →
      (∀ i i', i≠i' → AtMost (fun j => p i (z j)=0 ∧ p i' (z j)=0) k) →
      SparseCost (fun i j => p i (z j)=0) n m q E C := by
  let a := (d+1)*(d+1)
  refine ⟨richExponent (exponent a) q,richPrice (exponent a) (fee a) k,Nat.succ_pos _,?_⟩
  intro I J p z m n hn A B u l
  exact rich (C:=fee a) (e:=exponent a) l (fun _ _ => planeCuts D inf u z) hn A B

end UnitCircleNetwork.Cutting

#check UnitCircleNetwork.Cutting.zeroCut
#print axioms UnitCircleNetwork.Cutting.zeroCut
#check UnitCircleNetwork.Cutting.algebra
#print axioms UnitCircleNetwork.Cutting.algebra
#check UnitCircleNetwork.Cutting.left
#print axioms UnitCircleNetwork.Cutting.left
#check UnitCircleNetwork.Cutting.right
#print axioms UnitCircleNetwork.Cutting.right
#check UnitCircleNetwork.Cutting.control
#print axioms UnitCircleNetwork.Cutting.control
#check UnitCircleNetwork.Cutting.planeCuts
#print axioms UnitCircleNetwork.Cutting.planeCuts
#check UnitCircleNetwork.Cutting.incidences
#print axioms UnitCircleNetwork.Cutting.incidences
#check UnitCircleNetwork.Cutting.count
#print axioms UnitCircleNetwork.Cutting.count
#check UnitCircleNetwork.Cutting.Control.gain
#print axioms UnitCircleNetwork.Cutting.Control.gain
#check UnitCircleNetwork.Cutting.richPlane
#print axioms UnitCircleNetwork.Cutting.richPlane
