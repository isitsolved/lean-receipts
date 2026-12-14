import Card
set_option autoImplicit false
namespace Grid

def Step (x r u t : Nat) := x ≤ u ∧ u ≤ x+2 ∧ (x=u → r<t)

inductive Route : Nat → Nat → Nat → Nat → Cells → Prop where
  | last (x r : Nat) (h : r ≤ 1) : Route x x r 0 (pt x r)
  | more {m x r u t n T} : r ≤ 1 → Step x r u t → Route m u t n T →
      Route m x r (n+1) (cup (pt x r) T)

def Front (S : Cells) (x r : Nat) :=
  S x r ∧ ∀ i j, S i j → x ≤ i ∧ (x=i → r ≤ j)
def PathOK (S : Cells) (x m : Nat) :=
  Sub S (Strip m) ∧ Hit S m ∧ ∀ i, x ≤ i → i<m → Hit S i ∨ Hit S (i+1)

theorem Route.front {m x r n S} (p : Route m x r n S) : Front S x r := by
  induction p with
  | last => simp [pt,Front]
  | more _ a _ h =>
    refine ⟨.inl ⟨rfl,rfl⟩,?_⟩
    rintro i j (⟨rfl,rfl⟩|f)
    · exact ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩
    · have := h.2 i j f
      unfold Step at a
      omega

theorem Route.props {m x r n S} (p : Route m x r n S) : PathOK S x m := by
  induction p with
  | last r h =>
    refine ⟨?_,⟨r,h,rfl,rfl⟩,by intros; omega⟩
    rintro i j ⟨rfl,rfl⟩; exact ⟨Nat.le_refl _,h⟩
  | @more x r u t n T h a p k =>
    have e := k.1 p.front.1
    unfold Step at a
    unfold Strip at e
    have lift {i} (b : Hit T i) : Hit (cup (pt x r) T) i := by
      obtain ⟨j,b,v⟩ := b
      exact ⟨j,b,.inr v⟩
    refine ⟨?_,lift k.2.1,?_⟩
    · rintro i j (⟨rfl,rfl⟩|v)
      · exact ⟨by omega,h⟩
      · exact k.1 v
    · intro i l z
      by_cases d : i=x
      · exact .inl ⟨r,h,.inl ⟨d,rfl⟩⟩
      by_cases b : u≤i
      · exact (k.2.2 i b z).imp lift lift
      · have g : i+1=u := by omega
        right; rw [g]; exact lift ⟨t,e.2,p.front.1⟩

theorem Route.rep {m x r n S} (p : Route m x r n S) :
    ∃ L : Points, L.length=n+1 ∧ cells L=S := by
  induction p with
  | last r _ =>
    refine ⟨[(m,r)],rfl,?_⟩
    funext a b; simp [cells,pt]
  | @more x r u t n T h d p ih =>
    obtain ⟨L,l,rfl⟩ := ih
    refine ⟨(x,r)::L,by simp [l],?_⟩
    funext a b; simp [cells,cup,pt]

theorem Route.maxend {m x r n S} (p : Route m x r n S) : m ≤ x+2*n := by
  induction p with
  | last => omega
  | more _ e _ ih => unfold Step at e; omega

theorem pick {T : Cells} {u : Nat} (hit : Hit T u) (lo : ∀ i j, T i j → u≤i) :
    ∃ t, Front T u t := by
  by_cases a : T u 0
  · exact ⟨0,a,fun i j p => ⟨lo _ _ p,fun _ => Nat.zero_le _⟩⟩
  obtain ⟨t,b,p⟩ := hit
  refine ⟨t,p,?_⟩
  intro i j w
  refine ⟨lo _ _ w,fun e => ?_⟩
  have sj : j≠0 := by intro v; subst i j; exact a w
  omega

theorem find_next {S T : Cells} {x r m : Nat}
    (p : PathOK S x m) (f : Front S x r)
    (tail : ∀ i j, T i j ↔ S i j ∧ (i≠x ∨ j≠r))
    (non : ∃ i j, T i j) :
    ∃ u t, Step x r u t ∧ Front T u t ∧ PathOK T u m := by
  have lo (i j) (z : T i j) : x ≤ i ∧ (x=i → r<j) := by
    obtain ⟨s,a⟩ := (tail i j).mp z
    have := f.2 i j s
    omega
  have b : Sub T (Strip m) := fun i j h => p.1 ((tail _ _).mp h).1
  have later {i} (g : x<i) (h : Hit S i) : Hit T i := by
    obtain ⟨j,q,v⟩ := h
    exact ⟨j,q,(tail _ _).mpr ⟨v,.inl (by omega)⟩⟩
  have endhit : Hit T m := by
    by_cases h : x<m
    · exact later h p.2.1
    obtain ⟨i,j,z⟩ := non
    have := lo i j z
    have w := (b z).1
    rw [show m=i by omega]
    exact ⟨j,(b z).2,z⟩
  have next : ∃ u, u≤x+2 ∧ Hit T u ∧ ∀ i j, T i j → u ≤ i := by
    by_cases h : Hit T x
    · exact ⟨x,by omega,h,fun _ _ z => (lo _ _ z).1⟩
    have s (i j) (z : T i j) : x<i := by
      have := (lo i j z).1
      have q : x ≠ i := by intro e; subst i; exact h ⟨j,(b z).2,z⟩
      omega
    by_cases d : Hit T (x+1)
    · exact ⟨x+1,by omega,d,s⟩
    have t (i j) (z : T i j) : x+2≤i := by
      have := s i j z
      have q : x+1 ≠ i := by intro e; subst i; exact d ⟨j,(b z).2,z⟩
      omega
    have m2 : x+2 ≤ m := by obtain ⟨j,_,z⟩ := endhit; exact t _ _ z
    have e := (p.2.2 (x+1) (by omega) (by omega)).resolve_left (fun v => d (later (by omega) v))
    exact ⟨x+2,by omega,later (by omega) e,t⟩
  obtain ⟨u,h,j,k⟩ := next
  obtain ⟨t,a⟩ := pick j k
  have l := lo _ _ a.1
  refine ⟨u,t,⟨l.1,h,l.2⟩,a,b,endhit,?_⟩
  intro i c z
  by_cases e : i=u
  · exact .inl (e.symm ▸ j)
  exact (p.2.2 i (by omega) z).imp (later (by omega)) (later (by omega))

theorem parse_route (L : Points) {m x r} (a : PathOK (cells L) x m)
    (f : Front (cells L) x r) : ∃ n, n+1 ≤ L.length ∧ Route m x r n (cells L) := by
  let T := (L.erase (x,r)).filter (· != (x,r))
  have p : (x,r) ∈ L := f.1
  have lt : T.length < L.length := by
    have h := List.length_filter_le (· != (x,r)) (L.erase (x,r))
    rw [List.length_erase_of_mem p] at h
    have := List.length_pos_of_mem p
    unfold T
    omega
  have e (i j) : cells T i j ↔ cells L i j ∧ (i≠x ∨ j≠r) := by
    simp only [cells,T,List.mem_filter,bne_iff_ne]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨List.mem_of_mem_erase h,by simp only [ne_eq, Prod.mk.injEq] at *; grind⟩
    · rintro ⟨h,k⟩
      have z : (i,j) ≠ (x,r) := by simp; grind
      exact ⟨(List.mem_erase_of_ne z).mpr h,z⟩
  have dec : cells L = cup (pt x r) (cells T) := by
    funext i j
    simp only [cup,pt,e]
    have := f.1
    grind
  have small := (a.1 f.1).2
  by_cases v : ∃ i j, cells T i j
  · obtain ⟨u,t,d,c,b⟩ := find_next a f e v
    obtain ⟨n,h,q⟩ := parse_route T b c
    exact ⟨n+1,by omega,by rw [dec]; exact .more small d q⟩
  · have z : cells L = pt x r := by
      rw [dec]
      funext i j
      have : ¬cells T i j := fun h => v ⟨i,j,h⟩
      simp [cup,this]
    obtain ⟨j,_,g⟩ := a.2.1
    rw [z] at g
    have y := g.1
    refine ⟨0,by omega,?_⟩
    rw [z,y]
    exact .last _ _ small
termination_by L.length

def Run (w : Bool) (m x r n : Nat) (S : Cells) :=
  Route m x r n S ∧ (w=true → Spark S)

theorem disrow {u v x y S} (p : Front S u v) (q : Front S x y) : u=x ∧ v=y := by
  have := p.2 _ _ q.1
  have := q.2 _ _ p.1
  omega

theorem single_head {T x r u t} (f : Front T u t) (h : Step x r u t) :
    ¬T x r := by
  intro p
  have := f.2 _ _ p
  unfold Step at h
  omega

theorem new_spark {m u t n T x r} (h : Route m u t n T) (e : Step x r u t)
    (s : r ≤ 1) :
    Spark (cup (pt x r) T) ↔ Spark T ∨ (u ≤ x+1 ∧ r≠t) := by
  have f := h.front
  have a := (h.props.1 f.1).2
  unfold Step at e
  constructor
  · rintro ⟨i,j,d,p,q⟩
    unfold Near at d
    rcases p with ⟨rfl,rfl⟩|p <;> rcases q with ⟨rfl,g⟩|q
    · omega
    · have b := f.2 _ _ q
      by_cases z : t=0
      · subst t
        left; exact ⟨u,j,by unfold Near; omega,f.1,q⟩
      · right; omega
    · have b := f.2 _ _ p
      by_cases z : t=1
      · subst t
        left; exact ⟨i,u,by unfold Near; omega,p,f.1⟩
      · right; omega
    · exact .inl ⟨i,j,d,p,q⟩
  · rintro (⟨i,j,d,p,q⟩|⟨k,l⟩)
    · exact ⟨i,j,d,.inr p,.inr q⟩
    · rcases (show (r=0 ∧ t=1) ∨ (r=1 ∧ t=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨x,u,by unfold Near; omega,.inl ⟨rfl,rfl⟩,.inr f.1⟩
      · exact ⟨u,x,by unfold Near; omega,.inr f.1,.inl ⟨rfl,rfl⟩⟩

theorem run_optimal (k : Nat) (S : Cells) :
    Optimal (board (2*k) 1) S ↔ Run true (2*k) 0 0 (k+1) S ∨ Run true (2*k) 0 1 (k+1) S := by
  constructor
  · rintro ⟨b,w,L,rfl,u⟩
    obtain ⟨M,j,f,g⟩ := strip_attain k
    have ub := u M f g
    obtain ⟨a,p⟩ := (strip_iff b).mp w
    obtain ⟨r,e⟩ := pick a.1 (fun _ _ _ => Nat.zero_le _)
    have s := (b e.1).2
    obtain ⟨n,h,q⟩ := parse_route L (m:=2*k) ⟨b,a.2.1,fun i _ => a.2.2 i⟩ e
    obtain ⟨V,l,v⟩ := q.rep
    have t := u V (by rw [v]; exact b) (by rw [v]; exact w)
    have nn : n=k+1 := by have := strip_min b w; omega
    subst n
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · exact .inl ⟨q,fun _ => p⟩
    · exact .inr ⟨q,fun _ => p⟩
  · have aux {r} (h : Run true (2*k) 0 r (k+1) S) : Optimal (board (2*k) 1) S := by
      obtain ⟨q,p⟩ := h
      obtain ⟨b,endhit,z⟩ := q.props
      obtain ⟨L,l,v⟩ := q.rep
      have u : Support (2*k) S := ⟨⟨r,(b q.front.1).2,q.front.1⟩,endhit,fun i => z i (by omega)⟩
      exact ⟨b,ladder b u (p rfl),L,v,fun M a w => by rw [l]; exact strip_min a w⟩
    exact fun h => h.elim aux aux

def Need (w : Bool) (x r u t : Nat) := if u ≤ x+1 ∧ r≠t then false else w

def Branch (w : Bool) (m x r n u t : Nat) (S : Cells) :=
  Step x r u t ∧ Image (cup (pt x r)) (Run (Need w x r u t) m u t n) S

theorem branches {w m x r n S} (s : r ≤ 1) :
    Run w m x r (n+1) S ↔ ∃ u t, Branch w m x r n u t S := by
  constructor
  · rintro ⟨p,h⟩
    cases p with
    | more _ e f =>
      refine ⟨_,_,e,_,⟨f,?_⟩,rfl⟩
      unfold Need
      split
      · simp
      · intro a; exact ((new_spark f e s).mp (h a)).resolve_right (by assumption)
  · rintro ⟨u,t,e,T,⟨f,g⟩,rfl⟩
    refine ⟨.more s e f,fun a => (new_spark f e s).mpr ?_⟩
    by_cases v : u ≤ x+1 ∧ r≠t
    · exact .inr v
    · exact .inl (g (by simp [Need,v,a]))

theorem head_inj {A B : Cells} {x r : Nat} (a : ¬A x r) (b : ¬B x r)
    (e : cup (pt x r) A = cup (pt x r) B) : A=B := by
  funext i j
  have eq := congrFun (congrFun e i) j
  simp only [cup,pt] at eq
  grind

theorem branch_unique {w m x r n u t v l S} (p : Branch w m x r n u t S)
    (q : Branch w m x r n v l S) : u=v ∧ t=l := by
  obtain ⟨e,A,⟨a,_⟩,rfl⟩ := p
  obtain ⟨d,B,⟨b,_⟩,h⟩ := q
  have eq := head_inj (single_head a.front e) (single_head b.front d) h
  subst B
  exact disrow a.front b.front

theorem branch_count {w m x r n u t z} (e : Step x r u t)
    (c : Counts (Run (Need w x r u t) m u t n) z) :
    Counts (Branch w m x r n u t) z := by
  have g := c.image (cup (pt x r)) (fun _ _ a b =>
    head_inj (single_head a.1.front e) (single_head b.1.front e))
  exact g.congr (fun _ => ⟨fun h => ⟨e,h⟩,fun h => h.2⟩)

theorem five {w : Bool} {m x r n a b c e f : Nat} (s : r ≤ 1)
    (dbl : Counts (Run false m x 1 n) a)
    (stay : Counts (Run w m (x+1) r n) b)
    (flip : Counts (Run false m (x+1) (1-r) n) c)
    (long0 : Counts (Run w m (x+2) 0 n) e)
    (long1 : Counts (Run w m (x+2) 1 n) f) :
    Counts (Run w m x r (n+1)) ((if r=0 then a else 0)+(b+c)+(e+f)) := by
  let B := Branch w m x r n
  have z : Counts (B x 1) (if r=0 then a else 0) := by
    by_cases v : r=0
    · rw [if_pos v]
      apply branch_count (by unfold Step; omega)
      simpa [Need,v] using dbl
    · rw [if_neg v]
      apply zero
      intro U p
      have := p.1
      unfold Step at this
      omega
  have u : Counts (B (x+1) r) b := by
    apply branch_count (by unfold Step; omega)
    simpa [Need] using stay
  have v : Counts (B (x+1) (1-r)) c := by
    apply branch_count (by unfold Step; omega)
    simpa [Need,show r≠1-r by omega] using flip
  have g : Counts (B (x+2) 0) e := by
    apply branch_count (by unfold Step; omega)
    simpa [Need] using long0
  have h : Counts (B (x+2) 1) f := by
    apply branch_count (by unfold Step; omega)
    simpa [Need] using long1
  have t := u.plus v (by intro S p q; have := branch_unique p q; omega)
  have l := g.plus h (by intro S p q; have := branch_unique p q; omega)
  have o := z.plus t (by
    rintro S p (q|q) <;> have := branch_unique p q <;> omega)
  apply (o.plus l (by
    rintro S (p|(p|p)) (q|q) <;> have := branch_unique p q <;> omega)).congr
  intro S
  rw [branches s]
  constructor
  · rintro ((p|(p|p))|(p|p)) <;> exact ⟨_,_,p⟩
  · rintro ⟨i,j,p⟩
    have d := p.1
    have k : j ≤ 1 := by
      obtain ⟨_,⟨q,_⟩,_⟩ := p.2
      exact (q.props.1 q.front.1).2
    unfold Step at d
    rcases (show i=x ∨ i=x+1 ∨ i=x+2 by omega) with rfl|rfl|rfl
    · have eq : j=1 := by omega
      subst j; exact .inl (.inl p)
    · rcases (show j=r ∨ j=1-r by omega) with l'|l' <;> rw [l'] at p
      · exact .inl (.inr (.inl p))
      · exact .inl (.inr (.inr p))
    · rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · exact .inr (.inl p)
      · exact .inr (.inr p)
end Grid

