import SharpCore

/-! The common graph construction. The first d labels encode the small parts;
    the last w positions form one further (largest) part. -/
namespace DMatch.Sharp
open Classical Graph
noncomputable section
set_option autoImplicit false

variable {n d p q b w m r : Nat} {g : Nat → Nat}

/-- Required properties of the labels in the prefix [0,d). -/
structure Pieces (d b w : Nat) (g : Nat → Nat) : Prop where
  below : ∀ i, i < d → g i < b
  span : ∀ i j, i < d → j < d → g i = g j → j < i+w
  twin : 2 ≤ d → ∀ i, i < d → ∃ j, j < d ∧ j ≠ i ∧ g j = g i

/-- A witness with the attained degree, the cap on *all* cliques, the
matching (including both endpoints), and both optimality assertions. -/
structure Certificate (G : Graph (Fin n)) (d p q m r : Nat) : Prop where
  enum : G.vs = List.finRange n
  order : n = 2*m+q
  low : G.Low allV d
  attained : ∃ x, G.degree allV x = d
  cap : ∀ C : S (Fin n), (∀ ⦃x y⦄, C x → C y → x ≠ y → G.E x y) → G.c C ≤ p+1
  close : ∀ x y, x = y ∨ G.E x y ∨ ∃ z, G.E x z ∧ G.E z y
  matching : ∃ P, G.Best allV P ∧ G.c P = 2*m
  dominating : ∃ D, G.Dom allV D ∧ G.c D = r ∧ ∀ A, G.Dom allV A → r ≤ G.c A

def color (d b : Nat) (g : Nat → Nat) (i : Nat) := if i < d then g i else b

theorem color_tail (s : Pieces d b w g) (i : Nat) : color d b g i ≠ b ↔ i < d := by
  unfold color; by_cases h : i < d
  · simp [h, Nat.ne_of_lt (s.below i h)]
  · simp [h]

theorem color_span (s : Pieces d b w g) (size : n = d+w)
    (i j : Nat) (_hi : i < n) (hj : j < n) (eq : color d b g i = color d b g j) :
    j < i+w := by
  by_cases a : i < d
  · have c := (color_tail s j).mp (by rw [← eq]; exact (color_tail s i).mpr a)
    exact s.span i j a c (by simpa [color,a,c] using eq)
  · have t : d ≤ i := by omega
    omega

theorem partner {i k : Nat} (_hi : i < k) (hk : 2 ≤ k) : ∃ j, j < k ∧ j ≠ i := by
  by_cases e : i = 0
  · exact ⟨1,by omega,by omega⟩
  · exact ⟨0,by omega,Ne.symm e⟩

theorem color_twin (s : Pieces d b w g) (size : n = d+w) (hd : 2 ≤ d) (hw : 2 ≤ w)
    (x : Fin n) : ∃ y : Fin n, y ≠ x ∧ color d b g y.val = color d b g x.val := by
  by_cases hi : x.val < d
  · obtain ⟨j,hj,neq,e⟩ := s.twin hd x.val hi
    refine ⟨⟨j,by omega⟩,fun h => neq (congrArg Fin.val h),?_⟩
    change color d b g j = color d b g x.val; simp [color,hi,hj,e]
  · obtain ⟨j,hj,neq⟩ := partner (i:=x.val-d) (k:=w) (by omega) hw
    have dj : ¬d+j < d := by omega
    refine ⟨⟨d+j,by omega⟩,?_,?_⟩
    · intro h; have : d+j = x.val := congrArg Fin.val h; omega
    · change color d b g (d+j) = color d b g x.val; simp [color,hi,dj]

/-- Two distinct colors give a dominating pair. Any proposed single point
misses its distinct same-color partner, unless the prefix is a singleton. -/
theorem domOptimal (s : Pieces d b w g) (size : n = d+w) (hd : 1 ≤ d) (hw : 1 ≤ w)
    (hw2 : 2 ≤ d → 2 ≤ w) :
    let G := multi n (color d b g)
    let r := if d = 1 then 1 else 2
    ∃ D, G.Dom allV D ∧ G.c D = r ∧ ∀ A, G.Dom allV A → r ≤ G.c A := by
  let G := multi n (color d b g)
  let f := color d b g
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨d,by omega⟩
  have fx : f x.val ≠ b := (color_tail s 0).mpr hd
  have fy : f y.val = b := by change color d b g d = b; simp [color]
  have e : G.E x y := fun u => fx (Eq.trans u fy)
  dsimp only
  by_cases one' : d=1
  · rw [if_pos one']
    refine ⟨one x,?_,G.onec x,?_⟩
    · intro t _; refine ⟨x,rfl,?_⟩
      by_cases t0 : t.val < d
      · left; apply Fin.ext; change t.val = 0; omega
      · right; intro z; exact t0 ((color_tail s t.val).mp (fun h => fx (Eq.trans z h)))
    · intro A h; obtain ⟨z,az,_⟩ := h (x:=x) trivial; exact G.pos az
  · rw [if_neg one']
    refine ⟨two x y,?_,G.twoc (G.ne e),?_⟩
    · intro t _; by_cases a : f x.val = f t.val
      · exact ⟨y,Or.inr rfl,Or.inr (fun u => e (a.trans (Eq.symm u)))⟩
      · exact ⟨x,Or.inl rfl,Or.inr a⟩
    · intro A h; obtain ⟨z,az,_⟩ := h (x:=x) trivial
      have two' : 2 ≤ d := by omega
      obtain ⟨t,tz,same⟩ := color_twin s size two' (hw2 two') z
      obtain ⟨u,au,se⟩ := h (x:=t) trivial
      have uz : u ≠ z := by
        intro eq; subst u
        rcases se with a|a; exact tz a; exact a same.symm
      exact G.ge2 au az uz

/-- One construction works whenever the requested matching saturates the
prefix vertex cover, or leaves at most one vertex exposed. -/
theorem build (s : Pieces d b w g) (hd : 1 ≤ d) (hw : 1 ≤ w) (hw2 : 2 ≤ d → 2 ≤ w)
    (bp : b ≤ p) (size : n = d+w) (ord : n = 2*m+q) (width : w ≤ m+q)
    (opt : m = d ∨ q ≤ 1) :
    Certificate (multi n (color d b g)) d p q m (if d = 1 then 1 else 2) := by
  let f := color d b g
  let G := multi n f
  let K : S (Fin n) := fun x => x.val < d
  have total : G.c allV = n := multiCount n f
  have cardK : G.c K = d := initial G (by omega) total
  have span := color_span s size
  have low : G.Low allV d := by
    intro x _
    let P : S (Fin n) := fun y => f x.val = f y.val
    have a : G.c P ≤ w := fiberBound G f w span x
    have b' : G.c (allV ∖ₛ P) + G.c P = G.c allV := G.sumdiff (fun _ _ => trivial)
    change d ≤ G.c (allV ∖ₛ P); omega
  have hit : ∃ z, G.degree allV z = d := by
    let z : Fin n := ⟨d,by omega⟩
    have ez : f z.val = b := by change color d b g d = b; simp [color]
    refine ⟨z,Eq.trans (G.exte (B:=K) ?_) cardK⟩
    intro y; change (True ∧ f z.val ≠ f y.val) ↔ y.val < d
    rw [true_and,ez,ne_comm]; exact color_tail s y.val
  refine ⟨rfl,ord,low,hit,?_,?_,?_,domOptimal s size hd hw hw2⟩
  · intro C cl; apply encodeBound G (fun x => f x.val)
    · intro x _; change color d b g x.val < p+1; unfold color
      split <;> rename_i h
      · have := s.below x.val h; omega
      · omega
    · intro x y cx cy eq; exact Classical.byContradiction (fun ne => cl cx cy ne eq)
  · intro x y; by_cases h : f x.val = f y.val
    · obtain ⟨z,_,e⟩ := G.near (v:=x) low trivial hd
      exact Or.inr (Or.inr ⟨z,e,fun t => e (h.trans (Eq.symm t))⟩)
    · exact Or.inr (Or.inl h)
  · obtain ⟨P,hp,c⟩ := shift G m (m+q) (by omega) (by omega) (by
      intro x y v eq
      have := span x.val y.val x.isLt y.isLt eq; omega)
    refine ⟨P,⟨hp,fun _ _ => trivial,?_⟩,c⟩
    intro Q hQ _
    rcases opt with eq|tiny
    · have cover : ∀ x y, G.E x y → K x ∨ K y := by
        intro x y e; by_cases hx : x.val < d
        · exact Or.inl hx
        · right; apply (color_tail s y.val).mp
          intro hy; apply e; change color d b g x.val = color d b g y.val
          rw [hy]; simp [color,hx]
      have := coverBound G cover hQ
      change G.c Q ≤ G.c P; omega
    · have := G.cap Q; obtain ⟨j,hj⟩ := G.ev hQ
      change G.c Q ≤ G.c P; omega

end
end DMatch.Sharp
