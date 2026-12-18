import Pack

/-! The dense exceptional order. Nonexistence of a dominating pair makes
any two vertices in the complement have a common neighbour. -/
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

def opp : Graph α where
  vs := G.vs
  uniq := G.uniq
  full := G.full
  E := fun x y => x ≠ y ∧ ¬G.E x y
  sym := fun _ _ h => ⟨Ne.symm h.1,fun e => h.2 (G.sym e)⟩
  irr := fun _ h => h.1 rfl

def Common := ∀ x y, ∃ z, G.E x z ∧ G.E y z

theorem oppHigh {d a : Nat} (lo : G.Low allV d) (size : G.c allV = d+a+1) :
    G.opp.High allV a := by
  intro x _
  have s : G.ball allV x ⊑ allV := fun _ _ => trivial
  have t : G.opp.nb allV x ⊑ allV := fun _ _ => trivial
  have b := G.disle s t (by
    rintro y ⟨_,eq|e⟩ h
    · exact h.2.1 eq.symm
    · exact h.2.2 e)
  rw [G.ballCard (x:=x) trivial] at b
  have h : d ≤ G.degree allV x := lo trivial
  change G.c (G.opp.nb allV x) ≤ a; omega

theorem oppCommon (bad : ¬∃ D, G.Dom allV D ∧ G.c D ≤ 2) : G.opp.Common := by
  intro x y
  have no : ¬G.Dom allV (two x y) := by
    intro h; apply bad; refine ⟨_,h,?_⟩
    change G.c (one x ∪ₛ one y) ≤ 2
    have b := G.push (one x) y; rw [G.onec] at b; exact b
  have ex : ∃ z, ¬G.taken (two x y) z := by
    apply Classical.byContradiction; intro none; apply no
    intro z _; exact Classical.byContradiction (fun h => none ⟨z,h⟩)
  obtain ⟨z,n⟩ := ex
  exact ⟨z,⟨fun e => n ⟨x,Or.inl rfl,Or.inl e.symm⟩,fun e => n ⟨x,Or.inl rfl,Or.inr e⟩⟩,
    ⟨fun e => n ⟨y,Or.inr rfl,Or.inl e.symm⟩,fun e => n ⟨y,Or.inr rfl,Or.inr e⟩⟩⟩

theorem stableBound {p : Nat} (cap : G.CapClique allV (p+1)) {x : α} {I : S α}
    (sub : I ⊑ G.nb allV x) (si : G.opp.Stable I) : G.c I ≤ p := by
  have ci : G.Clique I := by
    intro u v a b ne; exact Classical.byContradiction (fun h => si a b ⟨ne,h⟩)
  have z := cap _ (fun _ _ => trivial) (G.clqIns (x:=x) ci (fun _ h => (sub h).2))
  have noti : ¬I x := fun h => G.irr x (sub h).2
  rw [G.grow noti] at z; omega

theorem outsideDeg {a : Nat} (high : G.High allV a) (common : G.Common)
    {Y : S α} {x : α} (far : ∀ y, Y y → ¬G.sees x y) : G.High Y (a-1) := by
  intro y hy; obtain ⟨z,xz,yz⟩ := common x y
  have h := G.up (A:=G.nb Y y) (B:=G.nb allV y) (x:=z) (fun _ b => ⟨trivial,b.2⟩)
    (fun b => far z b.1 (Or.inr xz)) ⟨trivial,yz⟩
  have b : G.c (G.nb allV y) ≤ a := high trivial
  unfold degree; omega

theorem outsideSize {a : Nat} (high : G.High allV a) (common : G.Common)
    {Y : S α} {x : α} (far : ∀ y, Y y → ¬G.sees x y) : G.c Y ≤ a*(a-2) := by
  let T := G.nb allV x
  let R := fun y z => Y y ∧ T z ∧ G.E z y
  have l : ∀ y, Y y → 1 ≤ G.c (fun z => R y z) := by
    intro y hy; obtain ⟨z,xz,yz⟩ := common x y
    exact G.pos (x:=z) ⟨hy,⟨trivial,xz⟩,G.sym yz⟩
  have h : ∀ z, G.c (fun y => R y z) ≤ wt T (a-2) z := by
    intro z; by_cases t : T z
    · rw [point z t]
      obtain ⟨w,xw,zw⟩ := common x z
      have s : (fun y => R y z) ⊑ G.nb allV z := fun _ b => ⟨trivial,b.2.2⟩
      have q : two x w ⊑ G.nb allV z := by
        rintro u (rfl|rfl); exact ⟨trivial,G.sym t.2⟩; exact ⟨trivial,zw⟩
      have b := G.disle s q (by
        rintro u r (rfl|rfl)
        · exact far _ r.1 (Or.inl rfl)
        · exact far _ r.1 (Or.inr xw))
      rw [G.twoc (G.ne xw)] at b
      have le : G.c (G.nb allV z) ≤ a := high trivial; omega
    · rw [G.zero (fun _ b => t b.2.1)]; exact Nat.zero_le _
  have b := G.incidence R l h; rw [Nat.mul_one] at b
  exact Nat.le_trans b (Nat.mul_le_mul_right _ (show G.c T ≤ a from high trivial))

/-- In a common-neighbour graph two disjoint saturated cliques are impossible. -/
theorem noTwo {a : Nat} (ha : 1 ≤ a) (high : G.High allV a) (common : G.Common)
    {A B : S α} (ca : G.Clique A) (cb : G.Clique B) (na : G.c A = a) (nb' : G.c B = a)
    (sep : apart A B) : False := by
  have ia : A ⊑ allV := fun _ _ => trivial
  have ib : B ⊑ allV := fun _ _ => trivial
  have no : ∀ u v, A u → B v → ¬G.E u v := by
    intro u v au bv uv
    obtain ⟨z,uz,vz⟩ := common u v
    by_cases az : A z
    · have h := G.uniqueOut high ib cb nb' bv (x:=u) (y:=z)
        ⟨trivial,sep au⟩ ⟨trivial,sep az⟩ (G.sym uv) vz
      exact G.ne uz h
    · have h := G.uniqueOut high ia ca na au (x:=v) (y:=z)
        ⟨trivial,fun b => sep b bv⟩ ⟨trivial,az⟩ uv uz
      exact G.ne vz h
  obtain ⟨u,au⟩ := G.somev (A:=A) (by omega)
  obtain ⟨v,bv⟩ := G.somev (A:=B) (by omega)
  obtain ⟨z,uz,vz⟩ := common u v
  have az : ¬ A z := fun h => no z v h bv (G.sym vz)
  have sub : B ⊑ G.nb allV z := by
    intro b hb; obtain ⟨w,uw,bw⟩ := common u b
    have aw : ¬ A w := fun h => no w b h hb (G.sym bw)
    have e := G.uniqueOut high ia ca na au (x:=z) (y:=w) ⟨trivial,az⟩ ⟨trivial,aw⟩ uz uw
    rw [e]; exact ⟨trivial,G.sym bw⟩
  have h := G.up sub (x:=u) (sep au) ⟨trivial,G.sym uz⟩
  have le : G.c (G.nb allV z) ≤ a := high trivial; omega

theorem outsideClique {a d p : Nat} (ha : 4 ≤ a) (lo : G.Low allV d) (lt : p*(a-1) < d)
    (cap : G.CapClique allV (p+1)) (high : G.opp.High allV a) (common : G.opp.Common)
    (x : α) : ∃ A, A ⊑ G.nb allV x ∧ G.opp.Clique A ∧ G.c A = a := by
  let Y := G.nb allV x
  have far : ∀ y, Y y → ¬G.opp.sees x y := by
    rintro y h (e|e); exact G.ne h.2 e.symm; exact e.2 h.2
  have deg := G.opp.outsideDeg high common far
  have no : ¬ G.opp.CapClique Y (a-1) := by
    intro ca
    obtain ⟨I,i,si,b⟩ := G.opp.brooksPack Y (by omega) deg ca
    have bound := Nat.mul_le_mul_right (a-1) (G.stableBound cap i si)
    have dy : d ≤ G.c Y := lo trivial
    change G.c Y ≤ G.c I * (a-1) at b; omega
  have large : ∃ C, C ⊑ Y ∧ G.opp.Clique C ∧ a ≤ G.c C := by
    apply Classical.byContradiction; intro h; apply no
    intro C s c; change G.c C ≤ a-1
    have : ¬a ≤ G.c C := fun e => h ⟨C,s,c,e⟩; omega
  obtain ⟨C,s,c,sz⟩ := large
  obtain ⟨A,i,e⟩ := G.pick sz
  exact ⟨A,fun _ v => s (i v),fun _ _ u v => c (i u) (i v),e⟩

theorem exceptional {a d p : Nat} (ne : ∃ x : α, allV x) (lo : G.Low allV d)
    (hp : 2 ≤ p) (lt : p*(a-1) < d) (cap : G.CapClique allV (p+1))
    (size : G.c allV = d+a+1) : ∃ D, G.Dom allV D ∧ G.c D ≤ 2 := by
  apply Classical.byContradiction; intro bad
  have high := G.oppHigh lo size
  have common := G.oppCommon bad
  obtain ⟨x,_⟩ := ne
  have ha : 4 ≤ a := by
    have far : ∀ y, G.nb allV x y → ¬G.opp.sees x y := by
      rintro y h (e|e); exact G.ne h.2 e.symm; exact e.2 h.2
    have b : G.c (G.nb allV x) ≤ a*(a-2) := G.opp.outsideSize high common far
    have dx : d ≤ G.c (G.nb allV x) := lo trivial
    have h := Nat.mul_le_mul_right (a-1) hp
    by_cases q : a ≤ 3
    · have := Nat.mul_le_mul_right (a-2) q; omega
    · omega
  have get := G.outsideClique ha lo lt cap high common
  obtain ⟨A,_,ca,na⟩ := get x
  obtain ⟨u,au⟩ := G.somev (A:=A) (by omega)
  obtain ⟨B,i,cb,nb'⟩ := get u
  apply G.opp.noTwo (by omega) high common ca cb na nb'
  intro z az bz
  have e := (i bz).2
  exact (ca au az (G.ne e)).2 e
end
end DMatch.Graph
