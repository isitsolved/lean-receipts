import Spectrum
set_option autoImplicit false
namespace Wave.Shape

def combs : Nat → List Shape
  | 0 => [node tip tip]
  | m+1 => (combs m).map (node tip) ++ (combs m).map (fun a => node a tip)

theorem combs_len (m : Nat) : (combs m).length = 2^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [combs,ih,Nat.pow_succ,Nat.mul_two]

theorem comb_mem (s : Shape) (m : Nat) :
    s ∈ combs m ↔ s.size=m+2 ∧ s.spine := by
  induction m generalizing s with
  | zero =>
    cases s with
    | tip => simp [combs,size]
    | cat a b => simp [combs,spine]
    | node a b =>
      have := a.pos; have := b.pos
      by_cases h : a.size+b.size=2
      · have u := (unit a).mp (by omega)
        have v := (unit b).mp (by omega)
        subst a b; simp [combs,size,spine]
      · simp only [combs,List.mem_singleton,size,h,false_and,iff_false]
        intro e; cases e; simp [size] at h
  | succ m ih =>
    cases s with
    | tip => simp [combs,size]
    | cat a b => simp [combs,spine]
    | node a b =>
      simp only [combs,List.mem_append,List.mem_map]
      constructor
      · rintro (⟨x,h,e⟩|⟨x,h,e⟩) <;> obtain ⟨p,q⟩ := (ih x).mp h <;> cases e <;>
          simp [size,p,spine,q] <;> omega
      · rintro ⟨p,q⟩
        rw [spine] at q
        rcases q with ⟨rfl,z⟩|⟨rfl,z⟩
        · exact .inl ⟨b,(ih b).mpr ⟨by simp only [size] at p; omega,z⟩,rfl⟩
        · exact .inr ⟨a,(ih a).mpr ⟨by simp only [size] at p; omega,z⟩,rfl⟩

theorem map_unique {α β} {L : List α} (d : L.Nodup) {f : α → β}
    (j : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a=b) : (L.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun ha hb ne eq => ne (j _ ha _ hb eq)) d

theorem distinct (m : Nat) : (combs m).Nodup := by
  induction m with
  | zero => simp [combs]
  | succ m ih =>
    rw [combs,List.nodup_append]
    refine ⟨map_unique ih (by simp),map_unique ih (by simp),?_⟩
    intro a ha b hb e
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    have := ((comb_mem x m).mp hx).1
    cases e; simp [size] at this

theorem misses (a b : Shape) (l : Int) :
    ¬(node a b).plot l l l ∧
    ¬(node a b).plot l ((node a b).hi l) ((node a b).hi l) := by
  have := a.pos; have := b.pos
  have left := (a.row l).bound
  have right := (b.row (a.next l)).bound
  simp only [plot,flipY,union]
  constructor <;> rintro (h|h)
  all_goals
    first | have e := left h | have e := right h
    simp only [Box,hi,next,size] at e
    omega

theorem miss_left {s : Shape} {m : Nat} (h : s ∈ combs m) (l : Int) : ¬s.plot l l l := by
  obtain ⟨p,q⟩ := (comb_mem s m).mp h
  cases s with
  | tip => simp [size] at p
  | cat a b => simp [spine] at q
  | node a b => exact (misses a b l).1

theorem turn_inj {P Q : Cells} {c : Int} (e : flipY c P=flipY c Q) : P=Q := by
  funext x y
  have f := congrFun (congrFun e x) (c-y)
  simpa only [flipY,show c-(c-y)=y by omega] using f

theorem remove_dot {P Q : Cells} {l : Int} (p : ¬P l l) (q : ¬Q l l)
    (e : union (dot l) P = union (dot l) Q) : P=Q := by
  funext x y
  have d := congrFun (congrFun e x) y
  by_cases z : x=l ∧ y=l
  · rcases z with ⟨rfl,rfl⟩; simp [p,q]
  · simpa only [union,dot,z,false_or] using d

theorem plot_unique (m : Nat) (l : Int) :
    ∀ a ∈ combs m, ∀ b ∈ combs m, a.plot l = b.plot l → a=b := by
  induction m generalizing l with
  | zero => simp [combs]
  | succ m ih =>
    intro a ha b hb e
    have f := ((comb_mem a (m+1)).mp ha).1
    have g := ((comb_mem b (m+1)).mp hb).1
    have same : a.hi l=b.hi l := by unfold hi; rw [f,g]
    simp only [combs,List.mem_append,List.mem_map] at ha hb
    rcases ha with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩ <;> rcases hb with ⟨y,hy,rfl⟩|⟨y,hy,rfl⟩ <;>
      rw [plot,plot,same] at e <;> have z := turn_inj e
    · have p : ¬x.plot (tip.next l) l l := by
        intro u; have v := (x.row _).bound u; simp [Box,next,hi,size] at v <;> omega
      have q : ¬y.plot (tip.next l) l l := by
        intro u; have v := (y.row _).bound u; simp [Box,next,hi,size] at v <;> omega
      rw [ih _ x hx y hy (remove_dot p q z)]
    · have p : union (dot l) (x.plot (tip.next l)) l l := .inl ⟨rfl,rfl⟩
      rw [z] at p
      rcases p with p|p
      · exact False.elim (miss_left hy l p)
      · have := y.pos; simp only [plot,dot,next,hi] at p; omega
    · have p : union (tip.plot l) (y.plot (tip.next l)) l l := .inl ⟨rfl,rfl⟩
      rw [← z] at p
      rcases p with p|p
      · exact False.elim (miss_left hx l p)
      · have := x.pos; simp only [dot,next,hi] at p; omega
    · have nn : x.next l=y.next l := by simp only [hi,size] at same; unfold next hi; omega
      rw [nn] at z
      have p : ¬x.plot l (y.next l) (y.next l) := by
        intro u; have v := (x.row _).bound u; rw [← nn] at v; unfold Box next at v; omega
      have q : ¬y.plot l (y.next l) (y.next l) := by
        intro u; have v := (y.row _).bound u; unfold Box next at v; omega
      have comm (P Q : Cells) : union P Q=union Q P := by
        funext i j; simp [union,or_comm]
      rw [comm,comm (y.plot l)] at z
      rw [ih l x hx y hy (remove_dot p q z)]

def slowList (m : Nat) : List Cells :=
  let L := (combs m).map (fun a => a.plot 0)
  L ++ L.map (flipY (2*(m : Int)+2))

theorem has_corner (a b : Shape) (h : (node a b).spine) :
    (cat a b).plot 0 0 0 ∨ (cat a b).plot 0 ((node a b).hi 0) ((node a b).hi 0) := by
  rw [spine] at h
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact .inl (.inl ⟨rfl,rfl⟩)
  · right; right
    have e : (node a tip).hi 0=a.next 0 := by simp [hi,size,next]; omega
    exact ⟨e,e⟩

theorem undo (a b : Shape) :
    flipY ((node a b).hi 0) ((node a b).plot 0) = (cat a b).plot 0 := by
  funext x y
  simp only [plot,flipY,Int.zero_add,show (node a b).hi 0-((node a b).hi 0-y)=y by omega]

theorem slow_distinct (m : Nat) : (slowList m).Nodup := by
  have h := map_unique (distinct m) (f:=fun a => a.plot 0) (plot_unique m 0)
  unfold slowList
  refine List.nodup_append.mpr ⟨h,map_unique h (fun _ _ _ _ => turn_inj),?_⟩
  intro P hp Q hq e
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  obtain ⟨_,v,rfl⟩ := List.mem_map.mp hq
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp v
  obtain ⟨f,g⟩ := (comb_mem x m).mp hx
  obtain ⟨u,w⟩ := (comb_mem y m).mp hy
  cases y with
  | tip => simp [size] at u
  | cat a b => simp [spine] at w
  | node a b =>
    have i : (node a b).hi 0=2*(m : Int)+2 := by unfold hi; omega
    rw [← i,undo] at e
    have d := has_corner a b w
    rw [← e,show (node a b).hi 0=x.hi 0 by unfold hi; omega] at d
    cases x with
    | tip => simp [size] at f
    | cat c j => simp [spine] at g
    | node c j => exact d.elim (misses c j 0).1 (misses c j 0).2

def Matches (m t : Nat) (P : Cells) :=
  ∃ (a b : Shape) (d : Bool), (node a b).size=m+2 ∧ board d a b 0=P ∧
    Exact 0 ((node a b).hi 0) P t

theorem slow_count (m : Nat) :
    (slowList m).Nodup ∧ (slowList m).length=2^(m+1) ∧
    ∀ P, P ∈ slowList m ↔ Matches m ((m+1)*(m+1+2)) P := by
  refine ⟨slow_distinct m,by simp [slowList,combs_len,Nat.pow_succ,Nat.mul_two],?_⟩
  have aux (a b : Shape) (d : Bool) (h : node a b ∈ combs m) :
      Matches m ((m+1)*(m+1+2)) (board d a b 0) := by
    obtain ⟨u,v⟩ := (comb_mem _ _).mp h
    have p := parallel d a b 0
    have w := (extremes d a b 0 (m+1) _ u p).2.2.2.mpr v
    exact ⟨a,b,d,u,rfl,w ▸ p⟩
  intro P
  simp only [slowList,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨x,h,rfl⟩|⟨_,⟨x,h,rfl⟩,rfl⟩) <;>
      obtain ⟨u,v⟩ := (comb_mem _ _).mp h <;> cases x with
    | tip => simp [size] at u
    | cat a b => simp [spine] at v
    | node a b =>
      first
      | exact aux a b false h
      | rw [← show (node a b).hi 0=2*(m : Int)+2 by unfold hi; omega,undo]
        exact aux a b true h
  · rintro ⟨a,b,d,z,rfl,e⟩
    have w := (extremes d a b 0 (m+1) _ z e).2.2.2.mp rfl
    have h := (comb_mem _ _).mpr ⟨z,w⟩
    cases d
    · exact .inl ⟨_,h,rfl⟩
    · refine .inr ⟨_,⟨_,h,rfl⟩,?_⟩
      rw [← show (node a b).hi 0=2*(m : Int)+2 by unfold hi; omega,undo]
      rfl

def diagonal (l r : Int) : Cells := fun x y => x=y ∧ l ≤ x ∧ x ≤ r ∧ (x-l)%2=0

theorem flat_plot {s : Shape} (h : s.flat) (l : Int) :
    s.plot l = diagonal l (s.hi l) := by
  induction s generalizing l with
  | tip =>
    funext x y
    simp only [plot,dot,diagonal,hi,size]; apply propext; omega
  | node a b => simp [flat] at h
  | cat a b i j =>
    rw [flat] at h
    rw [plot,i h.1,j h.2]
    have := a.pos; have := b.pos
    funext x y
    simp only [union,diagonal,hi,next,size]
    apply propext; omega

def sticks : Nat → Shape
  | 0 => tip
  | m+1 => cat tip (sticks m)
theorem sticks_spec (m : Nat) : (sticks m).size=m+1 ∧ (sticks m).flat := by
  induction m with
  | zero => exact ⟨rfl,trivial⟩
  | succ m ih => simp [sticks,size,flat,ih.1,ih.2]; omega

def fastList (m : Nat) : List Cells :=
  let r := 2*(m : Int)+2
  [diagonal 0 r,flipY r (diagonal 0 r)]

theorem fast_count (m : Nat) :
    (fastList m).Nodup ∧ (fastList m).length=2 ∧
    ∀ P, P ∈ fastList m ↔ Matches m (2*(m+1)+1) P := by
  let r := 2*(m : Int)+2
  have ne : diagonal 0 r ≠ flipY r (diagonal 0 r) := by
    intro e
    have p : diagonal 0 r 0 0 := by unfold diagonal r; omega
    rw [e] at p
    unfold flipY diagonal r at p; omega
  refine ⟨by simp [fastList,r] at ne ⊢; exact ne,rfl,?_⟩
  have form (a b : Shape) (d : Bool) (z : (node a b).size=m+2)
      (w : a.flat ∧ b.flat) : board d a b 0 =
      if d then diagonal 0 r else flipY r (diagonal 0 r) := by
    have f := flat_plot (s:=cat a b) w 0
    have i : (node a b).hi 0=r := by unfold r hi; omega
    rw [show (cat a b).hi 0=r from i] at f
    cases d
    · change flipY (0+(node a b).hi 0) ((cat a b).plot 0) = flipY r (diagonal 0 r)
      rw [f,i,Int.zero_add]
    · exact f
  have aux (d : Bool) :
      Matches m (2*(m+1)+1) (if d then diagonal 0 r else flipY r (diagonal 0 r)) := by
    have v := sticks_spec m
    have z : (node tip (sticks m)).size=m+2 := by simp only [size];omega
    have w : tip.flat ∧ (sticks m).flat := ⟨trivial,v.2⟩
    have p := parallel d tip (sticks m) 0
    have u := (extremes d tip (sticks m) 0 (m+1) _ z p).2.2.1.mpr w
    rw [← form _ _ _ z w]
    exact ⟨tip,sticks m,d,z,rfl,u ▸ p⟩
  intro P
  simp only [fastList,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl)
    · exact aux true
    · exact aux false
  · rintro ⟨a,b,d,z,rfl,p⟩
    have w := (extremes d a b 0 (m+1) _ z p).2.2.1.mp rfl
    rw [form a b d z w]
    cases d
    · exact .inr rfl
    · exact .inl rfl

end Wave.Shape

