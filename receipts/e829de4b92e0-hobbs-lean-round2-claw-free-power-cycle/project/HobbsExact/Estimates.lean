import Std

/- Integer estimates for parts C, E, F, G and H. The hypotheses denote
   explicit geometric facts to be obtained from the graph in each use. -/
namespace HobbsExact

namespace Ear

/-- With A = 4p/3, B = 8p/3, each alternating pair uses more
    than one third of the rim. No rounding or real p is needed here. -/
theorem alternating {q p w v s : Nat}
    (long : 4*p < q) (rim : w+v = q)
    (vw : 3*(v+s) < 8*p) (_gap : 3*(w+s) < 4*p ∨ 2*p < w+s) :
    q < 3*w := by omega

theorem no_triple {q a b c : Nat} (total : a+b+c = q)
    (ha : q < 3*a) (hb : q < 3*b) (hc : q < 3*c) : False := by omega

theorem far_parity {x y low p : Nat} (order : low ≤ x) (dist : 4*p < 3*(y-x))
    (span : 3*(y-low) < 8*p) :
    3*(x-low) ≤ 4*p ∧ 4*p < 3*(y-low) := by omega

theorem nonfar_split {m x y p q u v r : Nat}
    (order : m ≤ x ∧ x < y) (lower : x-m ≤ u)
    (far : 3*(v+q) < 3*(y-m)+8*p) (long : 4*p < q)
    (tri : u ≤ v+r) (gap : 3*(r+(y-x)) < 4*p ∨ 2*p < r+(y-x)) :
    2*p < r+(y-x) := by omega

end Ear

namespace Ports

theorem tree_budget {h b w : Nat}
    (shape : h=5 ∨ h=6) (spacing : 2*b ≤ h) (designated : w ≤ b)
    (triple : h=6 → b=3 → w ≤ 1) :
    (if h=5 then 12 else 14) + 10*b + 4*w ≤ 8*h := by
  split <;> omega

/-- At either end the connection closes against both arcs. -/
theorem port_table {w a r : Nat}
    (mark : w=9 ∨ w=10) (arc : 1 ≤ a ∧ a ≤ 4)
    (short : 17 ≤ r+a) (long : r+w-a ≤ 20) :
    (w=9 ∧ a=3 ∧ r=14) ∨ (w=9 ∧ a=4 ∧ 13≤r ∧ r≤15) ∨
    (w=10 ∧ a=4 ∧ 13≤r ∧ r≤14) := by omega

theorem forced_short {w a r : Nat}
    (mark : w=9 ∨ w=10) (arc : 1 ≤ a ∧ a ≤ 4) (le : r ≤ 28)
    (short : 17 ≤ r+a) (spectrum : r+a ≤ 20 ∨ 33 ≤ r+a)
    (spectrum' : r+w-a ≤ 20 ∨ 33 ≤ r+w-a) :
    3 ≤ a ∧ 13 ≤ r ∧ r ≤ 15 := by
  have h := port_table mark arc short (by omega)
  omega

theorem impossible_tripod {a b c : Nat}
    (ab : a+b=14) (bc : b+c=14) (ac : a+c=14)
    (even : a%2=0) : False := by omega

theorem rerouting {a b u v : Nat}
    (arcs : a+b ≤ 4) (paths : u+v ≤ 30)
    (c₁ : 17 ≤ u+a) (c₂ : 17 ≤ v+b)
    (p₁ : u+a=17 → 3 ≤ a) (p₂ : v+b=17 → 3 ≤ b) : False := by omega

theorem unlinked {w a b u v : Nat}
    (mark : w=9 ∨ w=10) (arcs : a+b+2 ≤ w)
    (lower₁ : 17 ≤ u+a) (lower₂ : 17 ≤ v+b)
    (upper₁ : u+w-a ≤ 20) (upper₂ : v+w-b ≤ 20)
    (gap : u+v+w-a-b ≤ 20 ∨ 33 ≤ u+v+w-a-b) : False := by omega

theorem triple {u v w z : Nat} (cap : u ≤ 15 ∧ v ≤ 15 ∧ w ≤ 15)
    (uv : 66 ≤ 2*(u+v)+9) (_vw : 66 ≤ 2*(v+w)+9) (wu : 66 ≤ 2*(w+u)+9)
    (extra : 1 ≤ z ∧ z ≤ 9)
    (gap : 3*(u+v+w+z) < 128 ∨ 64 < u+v+w+z) : False := by omega

end Ports

namespace Middle
structure Cluster where
  vertices : Nat
  rank : Nat
  contacts : Nat

def safe (c : Cluster) := 17*c.rank + 6*c.contacts ≤ 3*c.vertices

/-- The rank-one and rank-two cases do not need a table lookup. -/
theorem single {v : Nat} (edges : 17 ≤ 2*v) : safe ⟨v,1,0⟩ := by
  simp [safe]; omega

theorem theta {a b d v c : Nat}
    (order : a ≤ b ∧ b ≤ d) (lo : 17 ≤ a+b)
    (sizes : a+b+d ≤ 2*(v+1))
    (small : c > 0 → a ≤ 3) (count : 3 < b → c ≤ 1) :
    safe ⟨v,2,c⟩ := by
  simp only [safe]; omega

theorem from_table (c : Cluster) {v b : Nat} (lv : v ≤ c.vertices)
    (ub : c.contacts ≤ b) (row : 17*c.rank + 6*b ≤ 3*v) :
    safe c := by unfold safe; omega

def total (f : Cluster → Nat) (cs : List Cluster) := (cs.map f).sum
open Cluster

theorem aggregate {cs : List Cluster} (h : ∀ c ∈ cs, safe c) :
    17*total rank cs + 6*total contacts cs ≤ 3*total vertices cs := by
  induction cs with
  | nil => simp [total]
  | cons c cs ih =>
    have h₁ := h c (by simp)
    have h₂ := ih (fun x hx => h x (by simp [hx]))
    unfold safe at h₁
    simp only [total,List.map_cons,List.sum_cons] at h₂ ⊢
    omega

theorem after_two {n s : Nat} {cs : List Cluster}
    (h : ∀ c ∈ cs, safe c)
    (pack : total vertices cs + 2*(s-total contacts cs) ≤ n) :
    17*total rank cs+6*s ≤ 3*n := by
  have := aggregate h
  omega
end Middle

namespace High
structure Arc where
  path : Nat
  rim : Nat

def Nested (k : Nat) (a : Arc) : List Arc → Prop
  | [] => k ≤ 2*(a.path + a.rim)
  | b::bs => k + 2*b.rim ≤ 2*(a.path + b.path + a.rim) ∧ Nested k b bs

/-- The perimeter terms of nested representatives telescope exactly. -/
theorem telescope {k : Nat} {a : Arc} {bs : List Arc}
    (valid : Nested k a bs) :
    k*(1+bs.length) + 2*a.path ≤ 2*a.rim+4*(a.path+(bs.map Arc.path).sum) := by
  induction bs generalizing a with
  | nil =>
    rw [Nested] at valid
    simp
    omega
  | cons b bs ih =>
    rw [Nested] at valid
    have h := ih valid.2
    have h' := valid.1
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rw [←Nat.add_assoc,Nat.mul_add k (1+bs.length),Nat.mul_one]
    omega

theorem chain_charge {k e : Nat} {a : Arc} {bs : List Arc}
    (valid : Nested k a bs) (hw : e ≤ 2*a.path) :
    k*(1+bs.length) + e ≤ 2*a.rim+4*(a.path+(bs.map Arc.path).sum) := by
  have h := telescope valid
  omega

/-- A group may consist of one bridge or one r-chain. The rank is
    the sum of the bridge rank increments, including attachment costs. -/
structure Group where
  edges : Nat
  rank : Nat
  fee : Nat

def paid (k : Nat) (g : Group) := k*g.rank ≤ 4*g.edges + g.fee

theorem chain_paid {k e ed r : Nat} {a : Arc} {bs : List Arc}
    (nested : Nested k a bs) (hw : e ≤ 2*a.path)
    (outside : k*r+4*(a.path+(bs.map Arc.path).sum) ≤ 4*ed) :
    paid k ⟨ed,r+(1+bs.length),2*a.rim-e⟩ := by
  have h := chain_charge nested hw
  simp only [paid,Nat.mul_add k r]
  omega

theorem bridge_paid {k e r ports tour : Nat}
    (outside : k*r+tour ≤ 4*e) :
    paid k ⟨e,r+ports,k*ports-tour⟩ := by
  simp only [paid,Nat.mul_add k r]
  omega

def sum (f : Group → Nat) (gs : List Group) := (gs.map f).sum
open Group
theorem groups {k : Nat} {gs : List Group} (h : ∀ g ∈ gs, paid k g) :
    k*sum rank gs ≤ 4*sum edges gs + sum fee gs := by
  induction gs with
  | nil => simp [sum]
  | cons g gs ih =>
    have h₁ := h g (by simp)
    have h₂ := ih (fun a ha => h a (by simp [ha]))
    unfold paid at h₁
    simp only [sum,List.map_cons,List.sum_cons,Nat.mul_add] at h₂ ⊢
    omega

theorem rank_bound {gs : List Group} {p c units E R : Nat}
    (h : ∀ g ∈ gs, paid (p+2) g)
    (rank_count : R=1+sum rank gs)
    (edge_count : 4*E=2*c+2*units+4*sum edges gs)
    (budget : p+2+sum fee gs ≤ 2*c+2*units) :
    (p+2)*R ≤ 4*E := by
  have h₁ := groups h
  rw [rank_count,Nat.mul_add _ 1,Nat.mul_one]
  omega

theorem remove {p v r e : Nat} (hp : 2 ≤ p) (rank : v+r=e+1)
    (paid' : (p+2)*r ≤ 4*e) : (p-2)*r+4 ≤ 4*v := by
  have hm := Nat.mul_le_mul_right r hp
  have := Nat.sub_mul p 2 r
  rw [Nat.add_mul] at paid'
  omega
end High

end HobbsExact
#print axioms HobbsExact.Middle.after_two
#print axioms HobbsExact.High.rank_bound
