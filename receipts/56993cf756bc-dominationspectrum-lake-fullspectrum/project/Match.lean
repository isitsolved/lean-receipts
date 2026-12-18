import Finite

/-! Matchable vertex sets and the exchange argument. There is no assumption
of a min-max formula; a maximal removable set is constructed below. -/
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

/-- A set that is exactly covered by disjoint edges. -/
inductive Covered : S α → Prop where
  | nil : Covered noneV
  | edge {x y : α} {P : S α} : G.E x y → ¬ P x → ¬ P y → Covered P → Covered (P ∪ₛ two x y)

def ends (L : List (α × α)) := L.flatMap fun e => [e.1,e.2]
/-- An oriented listing of graph edges, with no repeated endpoint. -/
def IsMatching (L : List (α × α)) := (∀ e ∈ L, G.E e.1 e.2) ∧ (ends L).Nodup

theorem realize {P : S α} (h : G.Covered P) :
    ∃ L, G.IsMatching L ∧ (∀ x, x ∈ ends L ↔ P x) ∧ G.c P = 2 * L.length := by
  induction h with
  | nil => exact ⟨[],⟨by simp,by simp [ends]⟩,by simp [ends,noneV],G.nilc⟩
  | @edge x y P e a b _ ih =>
    obtain ⟨L,⟨m,n⟩,memb,cnt⟩ := ih
    have xy := G.ne e
    have ep : ends ((x,y)::L) = x :: y :: ends L := rfl
    have ap : apart P (two x y) := by intro z t h; rcases h with rfl | rfl; exact a t; exact b t
    refine ⟨(x,y)::L,⟨?_,?_⟩,?_,?_⟩
    · intro f hf; rcases List.mem_cons.mp hf with rfl|t; exact e; exact m _ t
    · rw [ep,List.nodup_cons,List.nodup_cons,List.mem_cons,memb,memb]; exact ⟨fun q => q.elim xy a,b,n⟩
    · intro z; rw [ep,List.mem_cons,List.mem_cons,memb]; unfold join two; exact or_assoc.symm.trans or_comm
    · rw [G.sep ap,G.twoc xy,cnt,List.length_cons]; omega

theorem ev {P : S α} (h : G.Covered P) : ∃ k, G.c P = 2*k := by
  obtain ⟨l,_,_,hl⟩ := G.realize h; exact ⟨_,hl⟩

theorem unpair {P : S α} (h : G.Covered P) {x : α} (hx : P x) :
    ∃ y Q, G.E x y ∧ ¬ Q x ∧ ¬ Q y ∧ G.Covered Q ∧ P = Q ∪ₛ two x y := by
  induction h with
  | nil => exact False.elim hx
  | @edge u v P e a b cp ih =>
    rcases hx with px | (eq | eq)
    · obtain ⟨y,Q,f,l,r,c,w⟩ := ih px
      subst P
      have aa : ¬Q u := fun z => a (Or.inl z)
      have bb : ¬Q v := fun z => b (Or.inl z)
      have un : ¬two x y u := fun z => a (Or.inr z)
      have vn : ¬two x y v := fun z => b (Or.inr z)
      refine ⟨y,Q ∪ₛ two u v,f,?_,?_,.edge e aa bb c,?_⟩
      · unfold join two; unfold two at un vn; simp only [not_or] at un vn; simp [l,Ne.symm un.1,Ne.symm vn.1]
      · unfold join two; unfold two at un vn; simp only [not_or] at un vn; simp [r,Ne.symm un.2,Ne.symm vn.2]
      · funext z; apply propext; unfold join; simp only [or_assoc,or_left_comm,or_comm]
    · subst x; exact ⟨v,P,e,a,b,cp,rfl⟩
    · subst x; refine ⟨u,P,G.sym e,b,a,cp,?_⟩; funext z; unfold join two; simp only [or_left_comm,or_comm]

/-- Alternating exchange, peeled one edge at a time. Either an exposed endpoint
can be moved, or the other covered set can be enlarged by two vertices. -/
theorem alternate {A B : S α} {x : α} (a : G.Covered A) (b : G.Covered B) (ax : A x) (bx : ¬B x) :
    (∃ t, B t ∧ ¬ A t ∧ G.Covered ((A ∖ₛ one x) ∪ₛ one t)) ∨
    (∃ t, A t ∧ ¬ B t ∧ t ≠ x ∧ G.Covered (B ∪ₛ two x t)) := by
  obtain ⟨y,Q,e,nx,ny,c,w⟩ := G.unpair a ax
  rw [w]
  have yx := Ne.symm (G.ne e)
  by_cases by' : B y
  · have eq : G.c Q + 2 = G.c A := by
      rw [w]
      rw [G.sep (by intro z hz h; rcases h with rfl | rfl; exact nx hz; exact ny hz : apart Q (two x y)),G.twoc (G.ne e)]
    rcases alternate b c by' ny with ⟨t,qt,bt,ct⟩|⟨t,bt,qt,ty,ct⟩
    · right
      have tx : t ≠ x := by intro h; subst t; exact nx qt
      have ty : t ≠ y := by intro h; subst t; exact ny qt
      have xn : ¬ ((B ∖ₛ one y) ∪ₛ one t) x := fun h => h.elim (fun v => bx v.1) (Ne.symm tx)
      have yn : ¬ ((B ∖ₛ one y) ∪ₛ one t) y := fun h => h.elim (fun v => v.2 rfl) (Ne.symm ty)
      refine ⟨t,Or.inl qt,bt,tx,?_⟩
      have iden : B ∪ₛ two x t = ((B ∖ₛ one y) ∪ₛ one t) ∪ₛ two x y := by
        funext z; apply propext; unfold join diff one two; by_cases h : z=y
        · subst z; simp [by']
        · simp [h,or_assoc,or_comm,or_left_comm]
      rw [iden]; exact .edge e xn yn ct
    · left
      have tx : t ≠ x := by intro h; subst t; exact bx bt
      refine ⟨t,bt,fun h => h.elim qt (fun r => r.elim tx ty),?_⟩
      have iden : ((Q ∪ₛ two x y) ∖ₛ one x) ∪ₛ one t = Q ∪ₛ two y t := by
        funext z; apply propext; unfold join diff one two; by_cases h : z=x
        · subst z; simp [nx,G.ne e]
        · simp [h,or_assoc]
      rw [iden]; exact ct
  · exact Or.inr ⟨y,Or.inr (Or.inr rfl),by',yx,.edge e bx by' b⟩
termination_by G.c A + G.c B
decreasing_by omega

def Best (A M : S α) := G.Covered M ∧ M ⊑ A ∧ ∀ P, G.Covered P → P ⊑ A → G.c P ≤ G.c M

theorem best (A : S α) : ∃ M, G.Best A M := by
  obtain ⟨m,⟨a,b⟩,c⟩ := maxBy (fun P => G.Covered P ∧ P ⊑ A) G.c
    ⟨noneV,.nil,fun _ h => False.elim h⟩ (G.c allV) (fun P _ => G.cap P)
  exact ⟨m,a,b,fun P p s => c P ⟨p,s⟩⟩

theorem swap {A P Q : S α} {x : α} (p : G.Best A P) (q : G.Best A Q) (a : P x) (b : ¬ Q x) :
    ∃ t, Q t ∧ ¬ P t ∧ G.Best A ((P ∖ₛ one x) ∪ₛ one t) := by
  rcases G.alternate p.1 q.1 a b with ⟨t,qt,pt,ct⟩|⟨t,pt,qt,tx,ct⟩
  · refine ⟨t,qt,pt,ct,?_,?_⟩
    · intro z h; rcases h with h|h; exact p.2.1 h.1; rw [show z=t from h]; exact q.2.1 qt
    · intro R r s
      rw [G.grow (show ¬(P ∖ₛ one x) t from fun h => pt h.1),G.drop a]
      exact p.2.2 _ r s
  · have ub := q.2.2 _ ct (by
      intro z hz; rcases hz with r | (rfl|rfl); exact q.2.1 r; exact p.2.1 a; exact p.2.1 pt)
    have lb := G.up (A:=Q) (B:=Q ∪ₛ two x t) (fun _ z => Or.inl z) b (Or.inr (Or.inl rfl)); omega

/-- x and y cannot be left exposed together. -/
def Linked (A : S α) (x y : α) := ∀ P, G.Best A P → ¬ P x → ¬ P y → False
def Loose (A : S α) := ∀ ⦃x⦄, A x → ∃ Q, G.Best A Q ∧ ¬ Q x

theorem linkedge {A : S α} {x y : α} (ax : A x) (ay : A y) (e : G.E x y) : G.Linked A x y := by
  intro P p px py
  have ub := p.2.2 _ (.edge e px py p.1) (by
    intro z hz; rcases hz with r | (rfl|rfl); exact p.2.1 r; exact ax; exact ay)
  have lb := G.up (A:=P) (B:=P ∪ₛ two x y) (fun _ z => Or.inl z) px (Or.inr (Or.inl rfl)); omega

theorem linksym {A : S α} {x y : α} (h : G.Linked A x y) : G.Linked A y x :=
  fun P p py px => h P p px py

theorem linktrans {A : S α} (l : G.Loose A) {x y z : α} (ay : A y)
    (xy : G.Linked A x y) (yz : G.Linked A y z) (xz : x ≠ z) : G.Linked A x z := by
  intro P p px pz
  have py := Classical.byContradiction (fun n => xy P p px n)
  obtain ⟨Q,q,qy⟩ := l ay
  obtain ⟨t,_,_,b⟩ := G.swap p q py qy
  have n : ¬ ((P ∖ₛ one y) ∪ₛ one t) y := by
    intro a; rcases a with a|a; exact a.2 rfl
    have h : ¬P t := by assumption
    rw [← (show y=t from a)] at h; exact h py
  by_cases te : x=t
  · exact yz _ b n (fun h => h.elim (fun v => pz v.1) (fun a => xz (te.trans (Eq.symm a))))
  · exact xy _ b (fun h => h.elim (fun v => px v.1) te) n

/-- Delete as many vertices as possible while paying for each deletion by one
edge in the original matching bound. No remaining vertex is compulsory. -/
theorem cut {M : S α} (m : G.Best allV M) :
    ∃ K P, G.Best (allV ∖ₛ K) P ∧ G.Loose (allV ∖ₛ K) ∧ G.c P + 2 * G.c K ≤ G.c M := by
  let Good : S α → Prop := fun K => ∀ B, G.Covered B → B ⊑ (allV ∖ₛ K) → G.c B + 2*G.c K ≤ G.c M
  have none : Good noneV := by
    intro B a _; rw [G.nilc]; simpa using m.2.2 _ a (fun _ _ => trivial)
  obtain ⟨K,g,mx⟩ := maxBy Good G.c ⟨_,none⟩ (G.c allV) (fun P _ => G.cap P)
  obtain ⟨P,p⟩ := G.best (allV ∖ₛ K)
  refine ⟨K,P,p,?_,g _ p.1 p.2.1⟩
  intro x ax; apply Classical.byContradiction; intro h
  have g' : Good (K ∪ₛ one x) := by
    intro B a i
    have i' : B ⊑ (allV ∖ₛ K) := fun _ b => ⟨trivial,fun k => (i b).2 (Or.inl k)⟩
    have j := p.2.2 _ a i'
    have j' : G.c P ≠ G.c B := by
      intro eq; apply h; refine ⟨B,⟨a,i',?_⟩,fun r => (i r).2 (Or.inr rfl)⟩
      intro U u v; rw [← eq]; exact p.2.2 U u v
    obtain ⟨_,bp⟩ := G.ev a; obtain ⟨_,cp⟩ := G.ev p.1
    have := g _ p.1 p.2.1; have := G.push K x; omega
  have := mx _ g'; rw [G.grow ax.2] at this; omega

end
end DMatch.Graph
