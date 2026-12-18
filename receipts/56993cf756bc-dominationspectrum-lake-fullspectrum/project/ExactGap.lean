import Statement

/-! Lower bound for the minimum of nu - gamma with fixed degree,
clique cap and number of exposed vertices. Every optimum is quantified
against all feasible competitors. No connectivity assumption. -/
namespace DMatch
open Classical
noncomputable section
set_option autoImplicit false

def gapHeight (d p : Nat) : Nat := max (d + (d+p-1)/p) (2 + 2*((d+1)/2))

def gapValue (d p q : Nat) : Nat :=
  if q = 0 then (gapHeight d p + 1)/2 - 2
  else if q = 1 then gapHeight d p / 2 - 2
  else d - 2

theorem gapListBound {α : Type} (G : Graph α) (L : List α) (nd : L.Nodup)
    (A : S α) (inc : ∀ x ∈ L, A x) : L.length ≤ G.c A := by
  induction L generalizing A with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    obtain ⟨xn,ln⟩ := List.nodup_cons.mp nd
    have ax := inc x (List.mem_cons.mpr (Or.inl rfl))
    have sub : ∀ y ∈ l, (A ∖ₛ one x) y := by
      intro y hy
      refine ⟨inc y (List.mem_cons.mpr (Or.inr hy)),?_⟩
      intro eq; rw [show y=x from eq] at hy; exact xn hy
    have := ih ln _ sub
    have := G.drop ax
    rw [List.length_cons]; omega

theorem Graph.gapMany {α : Type} (G : Graph α) (M : List (α × α)) (m : G.IsMatching M) :
    2*M.length ≤ G.c allV := by
  have bound := gapListBound G (Graph.ends M) m.2 allV (fun _ _ => trivial)
  have len : ∀ T : List (α × α), (Graph.ends T).length = 2*T.length := by
    intro T; induction T with
    | nil => rfl
    | cons e T ih =>
      rw [show Graph.ends (e::T) = e.1::e.2::Graph.ends T from rfl,
          List.length_cons,List.length_cons,ih,List.length_cons]; omega
  rw [len] at bound; exact bound

theorem Graph.gapLower {α : Type} (G : Graph α) {d p q : Nat}
    (ne : ∃ x : α, allV x) (lo : G.Low allV d) (hd : 1 ≤ d)
    (hp : 1 ≤ p) (cap : G.CapClique allV (p+1))
    {D : S α} {M : List (α × α)}
    (dm : ∀ F, G.Dom allV F → G.c D ≤ G.c F)
    (mm : ∀ L, G.IsMatching L → L.length ≤ M.length)
    (eq : G.c allV = 2*M.length + q) : G.c D + gapValue d p q ≤ M.length := by
  by_cases large : 2 ≤ q
  · obtain ⟨P,m⟩ := G.best allV
    obtain ⟨L,em,_,count⟩ := G.realize m.1
    have h := mm L em
    obtain ⟨F,f,b⟩ := G.plainAt lo hd m (by omega)
    have := dm F f
    rw [gapValue, if_neg (show q ≠ 0 by omega),if_neg (show q ≠ 1 by omega)]; omega
  obtain ⟨F,f,b⟩ := G.allOrder ne lo hd hp cap
  have b1 : 2*G.c D + (d+(d+p-1)/p) ≤ G.c allV + 4 := by have := dm F f; omega
  have b2 : G.c D + (d+1)/2 ≤ M.length + 1 := by
    by_cases sm : d = 1
    · obtain ⟨T,t,c⟩ := G.halfLive allV
      have h := dm T (fun _ v => t ⟨v,G.near lo v hd⟩)
      have h' : G.c (G.live allV) ≤ G.c allV := G.cap _
      omega
    obtain ⟨T,t,c⟩ := G.generalOrder lo (by omega) ne
    have := dm T t; omega
  unfold gapValue gapHeight
  split
  · omega
  · split <;> omega

/-- In particular the two optima and their exact deficiency always exist. -/
theorem Graph.gapOpt {α : Type} (G : Graph α) {d p : Nat}
    (ne : ∃ x : α, allV x) (lo : G.Low allV d) (hd : 1 ≤ d)
    (hp : 1 ≤ p) (cap : G.CapClique allV (p+1)) :
    ∃ (D : S α) (M : List (α × α)) (q : Nat),
       G.Dom allV D ∧ G.IsMatching M ∧ (∀ F, G.Dom allV F → G.c D ≤ G.c F) ∧
       (∀ L, G.IsMatching L → L.length ≤ M.length) ∧
       G.c allV = 2*M.length + q ∧ G.c D + gapValue d p q ≤ M.length := by
  obtain ⟨D,h,dm⟩ := minBy (G.Dom allV) G.c ⟨allV,fun _ x => G.self x⟩
  obtain ⟨P,b⟩ := G.best allV
  obtain ⟨T,t,_,_⟩ := G.realize b.1
  obtain ⟨M,m,mm⟩ := maxBy G.IsMatching List.length ⟨T,t⟩ (G.c allV)
    (fun L l => by have := G.gapMany L l; omega)
  let q := G.c allV - 2*M.length
  have eq : G.c allV = 2*M.length + q := by have := G.gapMany M m; unfold q; omega
  exact ⟨D,M,q,h,m,dm,mm,eq,G.gapLower ne lo hd hp cap dm mm eq⟩

/-- Raw interface. In addition to minimum-degree attainment, both optima are
certified against every feasible list. The deficiency equation is additive. -/
theorem exactGapLower {n : Nat} (hn : 0 < n) (E : Fin n → Fin n → Prop)
    (sym : ∀ x y, E x y → E y x) (irr : ∀ x, ¬ E x x)
    (ni : ∀ x, ∃ y, E x y) (p : Nat) (hp : 0 < p)
    (free : ¬ ∃ C : List (Fin n), C.Nodup ∧ C.length = p+2 ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → E x y) :
    ∃ (D : List (Fin n)) (M : List (Fin n × Fin n)) (δ q : Nat),
      D.Nodup ∧ (∀ x, x ∈ D ∨ ∃ y ∈ D, E x y) ∧
      (∀ e ∈ M, E e.1 e.2) ∧ (M.flatMap (fun e => [e.1,e.2])).Nodup ∧
      (∀ x, δ ≤ ((List.finRange n).filter (fun y => decide (E x y))).length) ∧
      (∃ x, ((List.finRange n).filter (fun y => decide (E x y))).length = δ) ∧
      (∀ F : List (Fin n), F.Nodup → (∀ x, x ∈ F ∨ ∃ y ∈ F, E x y) → D.length ≤ F.length) ∧
      (∀ L : List (Fin n × Fin n), (∀ e ∈ L, E e.1 e.2) →
        (L.flatMap (fun e => [e.1,e.2])).Nodup → L.length ≤ M.length) ∧
      n = 2*M.length + q ∧ D.length + gapValue δ p q ≤ M.length := by
  have nd : (List.finRange n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    rw [List.getElem_finRange, List.getElem_finRange] at eq
    have ij : i = j := congrArg Fin.val eq
    omega
  have full : ∀ x : Fin n, x ∈ List.finRange n := by
    intro x; apply List.mem_iff_getElem.mpr
    refine ⟨x.val,by rw [List.length_finRange]; exact x.isLt,?_⟩
    rw [List.getElem_finRange]; rfl
  let G : Graph (Fin n) := ⟨List.finRange n,nd,full,E,sym,irr⟩
  have ex : ∃ x : Fin n, allV x := ⟨⟨0,hn⟩,trivial⟩
  have cap : G.CapClique allV (p+1) := by
    intro C _ c
    apply Nat.le_of_not_gt; intro big
    obtain ⟨A,i,sz⟩ := G.pick (A:=C) (k:=p+2) big
    let W := (List.finRange n).filter (fun x => decide (A x))
    have mem : ∀ x, x ∈ W ↔ A x := by intro t; simp [W,List.mem_filter,full t]
    have len : W.length = G.c A := countFilter _ A
    apply free
    exact ⟨W,List.Pairwise.filter _ nd,len.trans sz,
      fun u a v b => c (i ((mem u).mp a)) (i ((mem v).mp b))⟩
  obtain ⟨low,hd⟩ := G.positiveDegree ex ni
  obtain ⟨J,M,q,h,m,_,mm,eq,c⟩ := G.gapOpt ex low hd hp cap
  obtain ⟨lo,x,dx⟩ := G.minimum ex
  have deg : ∀ t, ((List.finRange n).filter (fun y => decide (E t y))).length = G.degree allV t := by
    intro t; rw [countFilter]
    have h' : G.nb allV t = E t := by funext y; change (True ∧ E t y) = E t y; simp
    unfold Graph.degree; rw [h']; rfl
  let D := (List.finRange n).filter (fun t => decide (J t))
  have mem : ∀ t, t ∈ D ↔ J t := by intro t; simp [D,List.mem_filter,full t]
  let goodD := fun U : List (Fin n) => U.Nodup ∧ (∀ x, x ∈ U ∨ ∃ y ∈ U, E x y)
  have gd : goodD D := by
    refine ⟨List.Pairwise.filter _ nd,?_⟩
    intro t
    obtain ⟨w,jw,p⟩ := h (x:=t) trivial
    rcases p with rfl | e
    · exact Or.inl ((mem _).mpr jw)
    · exact Or.inr ⟨w,(mem w).mpr jw,G.sym e⟩
  obtain ⟨F,⟨fnod,fdom⟩,fm⟩ := minBy goodD List.length ⟨D,gd⟩
  have size : G.c allV = n := by rw [G.cardall]; exact List.length_finRange
  have len : D.length = G.c J := countFilter _ J
  have dmin := fm D gd
  exact ⟨F,M,G.minDegree,q,fnod,fdom,m.1,m.2,
    fun t => by rw [deg]; exact lo trivial,⟨x,(deg x).trans dx⟩,
    fun U un ud => fm U ⟨un,ud⟩,fun L le ln => mm L ⟨le,ln⟩,by omega,by omega⟩

#check @DMatch.exactGapLower
#print axioms DMatch.Graph.allOrder
#print axioms DMatch.Graph.plainAt
#print axioms DMatch.Graph.generalOrder
#print axioms DMatch.Graph.gapLower
#print axioms DMatch.Graph.gapOpt
#print axioms DMatch.exactGapLower
end
end DMatch
