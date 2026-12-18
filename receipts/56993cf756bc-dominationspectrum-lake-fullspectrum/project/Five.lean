import Incidence

/-! Dense odd order: construct a five-cycle directly from the common-neighbour
condition. Five consecutive triples cannot all miss vertices. -/
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

def miss (x y z : α) (A : S α) : S α := fun t => A t ∧ ¬G.E x t ∧ ¬G.E y t ∧ ¬G.E z t

def big5 (x y z u v : α) (A : S α) := G.degree A x + G.degree A y + G.degree A z + G.degree A u + G.degree A v

def cnt5 (x y z u v : α) (A : S α) (w : α) := wt (G.nb A x) 1 w + wt (G.nb A y) 1 w +
    wt (G.nb A z) 1 w + wt (G.nb A u) 1 w + wt (G.nb A v) 1 w

theorem tot5 (x y z u v : α) (A : S α) : G.total (G.cnt5 x y z u v A) = G.big5 x y z u v A := by
  unfold cnt5 big5 degree; simp only [G.totAdd,G.totWt,Nat.mul_one]

theorem fivePt {x y z u v : α} (tf : G.TF) (xy : G.E x y) (yz : G.E y z) (zu : G.E z u)
    (uv : G.E u v) (vx : G.E v x) (A : S α) (w : α) :
    G.cnt5 x y z u v A w ≤ wt A 2 w := by
  have p : G.E x w → ¬G.E y w := fun h k => tf xy k (G.sym h)
  have q : G.E y w → ¬G.E z w := fun h k => tf yz k (G.sym h)
  have r : G.E z w → ¬G.E u w := fun h k => tf zu k (G.sym h)
  have s : G.E u w → ¬G.E v w := fun h k => tf uv k (G.sym h)
  have t : G.E v w → ¬G.E x w := fun h k => tf vx k (G.sym h)
  by_cases a : A w
  · by_cases i : G.E x w <;> by_cases j : G.E y w <;> by_cases k : G.E z w <;>
      by_cases l : G.E u w <;> by_cases m : G.E v w <;>
      simp [cnt5,wt,nb,a,i,j,k,l,m] at p q r s t ⊢
  · simp [cnt5,wt,nb,a]

set_option maxHeartbeats 1800000 in
/-- A purely pointwise estimate. On the cycle an independent nonempty
neighbour set misses at most twice its deficit in the five triple windows. -/
theorem windowPt {x y z u v : α} (tf : G.TF) (xy : G.E x y) (yz : G.E y z) (zu : G.E z u)
    (uv : G.E u v) (vx : G.E v x) (A : S α) (w : α)
    (hit : A w → G.E x w ∨ G.E y w ∨ G.E z w ∨ G.E u w ∨ G.E v w) :
    wt (G.miss x y z A) 1 w + wt (G.miss y z u A) 1 w + wt (G.miss z u v A) 1 w +
      wt (G.miss u v x A) 1 w + wt (G.miss v x y A) 1 w +
      G.cnt5 x y z u v A w + G.cnt5 x y z u v A w ≤ wt A 4 w := by
  have p : G.E x w → ¬G.E y w := fun h k => tf xy k (G.sym h)
  have q : G.E y w → ¬G.E z w := fun h k => tf yz k (G.sym h)
  have r : G.E z w → ¬G.E u w := fun h k => tf zu k (G.sym h)
  have s : G.E u w → ¬G.E v w := fun h k => tf uv k (G.sym h)
  have t : G.E v w → ¬G.E x w := fun h k => tf vx k (G.sym h)
  by_cases a : A w
  · by_cases i : G.E x w <;> by_cases j : G.E y w <;> by_cases k : G.E z w <;>
      by_cases l : G.E u w <;> by_cases m : G.E v w <;>
      simp [cnt5,wt,nb,miss,a,i,j,k,l,m] at p q r s t hit ⊢
  · simp [cnt5,wt,nb,miss,a]

theorem noZero {A : S α} {d : Nat} {x y z u v : α}
    (tf : G.TF) (xy : G.E x y) (yz : G.E y z) (zu : G.E z u) (uv : G.E u v) (vx : G.E v x)
    (ax : A x) (ay : A y) (az : A z) (au : A u) (av : A v)
    (reg : ∀ t, A t → G.degree A t = d) (sm : G.c A ≤ 2*d + 3) (rich : G.Rich A)
    (w : α) (aw : A w) : G.E x w ∨ G.E y w ∨ G.E z w ∨ G.E u w ∨ G.E v w := by
  apply Classical.byContradiction; intro n
  simp only [not_or] at n
  obtain ⟨i,j,k,l,m⟩ := n
  have lb : ∀ t, A t → ¬G.E t w → t ≠ w → 2 ≤ G.degree (G.nb A w) t := by
    intro t at' tn tw
    have eq : (G.nb A w ∩ₛ G.nb A t) = G.nb (G.nb A w) t := by
      funext b; apply propext; unfold meet nb; simp [and_assoc,and_left_comm,and_comm]
    unfold degree; rw [← eq]; exact rich aw at' (Ne.symm tw) (fun h => tn (G.sym h))
  have a := lb x ax i (by intro h; subst w; exact m vx)
  have b := lb y ay j (by intro h; subst w; exact i xy)
  have c := lb z az k (by intro h; subst w; exact j yz)
  have e := lb u au l (by intro h; subst w; exact k zu)
  have f := lb v av m (by intro h; subst w; exact l uv)
  have bound := G.totLe (G.fivePt tf xy yz zu uv vx (G.nb A w))
  rw [G.tot5,G.totWt] at bound; unfold big5 at bound
  have dw : G.c (G.nb A w) = d := reg w aw
  have pt : ∀ t, (G.cnt5 x y z u v A t + wt (one w) 2 t) ≤ wt A 2 t := by
    intro t; by_cases eq : t=w
    · subst t; simp [wt,cnt5,nb,aw,i,j,k,l,m,one]
    · have h := G.fivePt tf xy yz zu uv vx A t
      simpa only [show wt (one w) 2 t = 0 from by simp [wt,one,eq], Nat.add_zero] using h
  have val := G.totLe pt
  rw [G.totAdd,G.tot5,G.totWt,G.onec,G.totWt] at val
  unfold big5 at val; rw [reg x ax,reg y ay,reg z az,reg u au,reg v av] at val
  omega

/-- If no set of at most three vertices dominates, all five windows miss
something. The pointwise bound only allows four misses in total. -/
theorem windows {A : S α} {d : Nat} {x y z u v : α}
    (tf : G.TF) (xy : G.E x y) (yz : G.E y z) (zu : G.E z u) (uv : G.E u v) (vx : G.E v x)
    (ax : A x) (ay : A y) (az : A z) (au : A u) (av : A v)
    (reg : ∀ t, A t → G.degree A t = d) (sm : G.c A ≤ 2*d + 3) (rich : G.Rich A) (hd : 4 ≤ d) :
    ∃ D, G.Dom A D ∧ G.c D ≤ 3 := by
  apply Classical.byContradiction; intro none
  have lower : ∀ a b c, 1 ≤ G.c (G.miss a b c A) := by
    intro a b c; apply Classical.byContradiction; intro zero
    apply none; refine ⟨(one a ∪ₛ one b) ∪ₛ one c,?_,?_⟩
    · intro t at'; apply Classical.byContradiction; intro nh
      exact zero (G.pos (A:=G.miss a b c A) (x:=t)
        ⟨at',fun e => nh ⟨a,Or.inl (Or.inl rfl),Or.inr e⟩,
         fun e => nh ⟨b,Or.inl (Or.inr rfl),Or.inr e⟩,fun e => nh ⟨c,Or.inr rfl,Or.inr e⟩⟩)
    · have := G.push (one a ∪ₛ one b) c; have := G.push (one a) b; have := G.onec a; omega
  have pt := fun w => G.windowPt tf xy yz zu uv vx A w
    (G.noZero tf xy yz zu uv vx ax ay az au av reg sm rich w)
  have val := G.totLe pt
  simp only [G.totAdd,G.tot5,G.totWt,Nat.mul_one] at val
  unfold big5 at val; rw [reg x ax,reg y ay,reg z az,reg u au,reg v av] at val
  have := lower x y z; have := lower y z u; have := lower z u v
  have := lower u v x; have := lower v x y; omega

theorem smallOdd {A : S α} {x y : α} {d : Nat} (tf : G.TF) (rich : G.Rich A)
    (ax : A x) (ay : A y) (xy : G.E x y) (reg : ∀ t, A t → G.degree A t = d)
    (sm : G.c A ≤ 2*d + 3) (pos : 0 < G.c (A ∖ₛ G.taken (two x y))) :
    ∃ D, G.Dom A D ∧ 2 * G.c D + 2*d ≤ G.c A + 4 := by
  obtain ⟨u,au,n⟩ := G.somev pos
  have ux : u ≠ x := fun e => n ⟨x,Or.inl rfl,Or.inl e⟩
  have uy : u ≠ y := fun e => n ⟨y,Or.inr rfl,Or.inl e⟩
  have nx : ¬ G.E u x := fun e => n ⟨x,Or.inl rfl,Or.inr (G.sym e)⟩
  have ny : ¬ G.E u y := fun e => n ⟨y,Or.inr rfl,Or.inr (G.sym e)⟩
  have xx := rich au ax ux nx
  have yy := rich au ay uy ny
  have p := G.disle (A:=G.nb A u ∩ₛ G.nb A x) (B:=G.nb A u ∩ₛ G.nb A y) (C:=G.nb A u)
    (fun _ r => r.1) (fun _ r => r.1) (fun _ a b => tf xy b.2.2 (G.sym a.2.2))
  have du : G.c (G.nb A u) = d := reg u au
  have hd : 4 ≤ d := by omega
  obtain ⟨v,uv,xv⟩ := G.somev (A:=G.nb A u ∩ₛ G.nb A x) (by omega)
  obtain ⟨z,uz,yz⟩ := G.somev (A:=G.nb A u ∩ₛ G.nb A y) (by omega)
  have e1 := G.totLe (G.fivePt tf xy yz.2 (G.sym uz.2) uv.2 (G.sym xv.2) A)
  rw [G.tot5,G.totWt] at e1
  unfold big5 at e1; rw [reg x ax,reg y ay,reg z uz.1,reg u au,reg v uv.1] at e1
  obtain ⟨D,a,b⟩ := G.windows tf xy yz.2 (G.sym uz.2) uv.2 (G.sym xv.2) ax ay uz.1 au uv.1 reg sm rich hd
  exact ⟨D,a,by omega⟩

end
end DMatch.Graph
