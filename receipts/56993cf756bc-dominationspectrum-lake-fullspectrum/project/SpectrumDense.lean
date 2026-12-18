import ExactGap
import SharpAll

/-! The two optimization directions share the same graph, clique,
matching and domination predicates. Throughout, `m` counts edges. -/
namespace DMatch.Spectrum
open Graph Sharp Classical
noncomputable section
set_option autoImplicit false
variable {n d p q g m r : Nat}

/-- A graph of order n with the displayed *exact* parameters. -/
structure Real (G : Graph (Fin n)) (d p q m r : Nat) : Prop where
  enum : G.vs = List.finRange n
  order : n = 2*m + q
  low : G.Low allV d
  attained : ∃ x, G.degree allV x = d
  cap : G.CapClique allV (p+1)
  matching : ∃ L, G.IsMatching L ∧ L.length = m ∧ ∀ T, G.IsMatching T → T.length ≤ m
  dominating : ∃ D, G.Dom allV D ∧ G.c D = r ∧ ∀ A, G.Dom allV A → r ≤ G.c A

/-- A dominating edge gives paths of length at most three, including
for the endpoints themselves. -/
def Short (G : Graph (Fin n)) : Prop := ∀ a b,
  a = b ∨ G.E a b ∨ (∃ c, G.E a c ∧ G.E c b) ∨ ∃ c e, G.E a c ∧ G.E c e ∧ G.E e b

theorem short {G : Graph (Fin n)} {x y} (e : G.E x y) (dom : G.Dom allV (two x y)) : Short G := by
  intro a b
  obtain ⟨u,hu,s⟩ := dom (x:=a) trivial
  obtain ⟨v,hv,t⟩ := dom (x:=b) trivial
  have step : u=v ∨ G.E u v := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr e
    · exact Or.inr (G.sym e)
    · exact Or.inl rfl
  rcases step with rfl|uv
  · rcases s with rfl|ua <;> rcases t with rfl|ub
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ub)
    · exact Or.inr (Or.inl (G.sym ua))
    · exact Or.inr (Or.inr (Or.inl ⟨u,G.sym ua,ub⟩))
  · rcases s with rfl|ua <;> rcases t with rfl|vb
    · exact Or.inr (Or.inl uv)
    · exact Or.inr (Or.inr (Or.inl ⟨v,uv,vb⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨u,G.sym ua,uv⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u,v,G.sym ua,uv,vb⟩))

theorem lower {G : Graph (Fin n)} (hd : 1 ≤ d) (hp : 1 ≤ p) (a : Real G d p q m r) :
    r + gapValue d p q ≤ m := by
  obtain ⟨x,_⟩ := a.attained
  obtain ⟨M,_,sz,best⟩ := a.matching
  obtain ⟨D,_,c,mn⟩ := a.dominating
  have eq : G.c allV = 2*M.length+q := by
    rw [G.cardall,a.enum,List.length_finRange,sz]; exact a.order
  rw [← sz,← c]
  exact G.gapLower ⟨x,trivial⟩ a.low hd hp a.cap (fun A h => by rw [c]; exact mn A h)
    (fun L h => by rw [sz]; exact best L h) eq

theorem dense (hd : 1 ≤ d) (hp : 1 ≤ p) (h : gapValue d p q ≤ g) (small : g+2 < d) :
    ∃ G : Graph (Fin (2*(g+2)+q)), Certificate G d p q (g+2) 2 ∧
      ∃ x y, G.E x y ∧ G.Dom allV (two x y) := by
  let m := g+2
  let n := 2*m+q
  let b := min p (d/2)
  let a := (d+b-1)/b
  let w := n-d
  have d2 : 2 ≤ d := by omega
  obtain ⟨_,bp,lo,lu,_,hi,he⟩ := shape d2 hp
  have ha : 2 ≤ a := Nat.le_trans lo lu
  have hq : q ≤ 1 := by
    by_cases u : 2 ≤ q
    · rw [gapValue,if_neg (show q ≠ 0 by omega),if_neg (show q ≠ 1 by omega)] at h; omega
    · omega
  have e : gapHeight d p = d+a := he
  have hn : d+a ≤ n := by
    unfold gapValue at h
    rw [e] at h
    split at h
    · omega
    · split at h <;> omega
  have aw : a ≤ w := by omega
  have base : b*(d/b) ≤ d := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  let f := stripe (d/b) a b d
  have s : Pieces d b w f := wider (stripes lo lu base hi) aw
  let G := multi n (color d b f)
  have c : Certificate G d p q m (if d=1 then 1 else 2) :=
    build s hd (by omega) (by omega) bp (by omega) rfl (by omega) (Or.inr hq)
  rw [if_neg (show d≠1 by omega)] at c
  obtain ⟨x,_⟩ := c.attained
  obtain ⟨y,_,exy⟩ := G.near (v:=x) c.low trivial hd
  refine ⟨G,c,x,y,exy,?_⟩
  intro z _
  by_cases k : G.E x z
  · exact ⟨x,Or.inl rfl,Or.inr k⟩
  · refine ⟨y,Or.inr rfl,Or.inr ?_⟩
    intro v; apply k; intro t; exact exy (Eq.trans t (Eq.symm v))
end
end DMatch.Spectrum
