import Match
import GOrder

/-! Decompose the graph left after deletion into closed blocks, using the
relation that two vertices cannot be simultaneously exposed. -/
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

/-- A vertex set closed under taking neighbours in A. -/
def Closed (A B : S α) := B ⊑ A ∧ ∀ ⦃x y⦄, B x → A y → G.E x y → B y

theorem lowClosed {A B : S α} {b : Nat} (lo : G.Low A b) (cl : G.Closed A B) : G.Low B b := by
  intro x bx; apply Nat.le_trans (lo (cl.1 bx)); apply G.mono
  intro y n; exact ⟨cl.2 bx n.1 n.2,n.2⟩

theorem liveClosed {A B : S α} {x : α} (cl : G.Closed A B) (bx : B x) (l : G.live A x) : G.live B x := by
  obtain ⟨y,ay,xy⟩ := l.2; exact ⟨bx,y,cl.2 bx ay xy,xy⟩

theorem splitCover {A B M : S α} (cl : G.Closed A B) (m : G.Covered M) (sub : M ⊑ A) :
    G.Covered (B ∩ₛ M) := by
  induction m with
  | nil => rw [show B ∩ₛ noneV = noneV from by funext t; simp [meet,noneV]]; exact .nil
  | @edge x y P xy px py _ ih =>
    have q := ih (fun _ p => sub (Or.inl p))
    have ax := sub (Or.inr (Or.inl rfl) : (P ∪ₛ two x y) x)
    have ay := sub (Or.inr (Or.inr rfl) : (P ∪ₛ two x y) y)
    by_cases bx : B x
    · have by' := cl.2 bx ay xy
      have eq : B ∩ₛ (P ∪ₛ two x y) = (B ∩ₛ P) ∪ₛ two x y := by
        funext t; by_cases tx : t=x
        · subst t; simp [meet,join,two,bx]
        by_cases ty : t=y
        · subst t; simp [meet,join,two,by']
        simp [meet,join,two,tx,ty]
      rw [eq]; exact .edge xy (fun h => px h.2) (fun h => py h.2) q
    · have by' : ¬B y := fun a => bx (cl.2 a ax (G.sym xy))
      have eq : B ∩ₛ (P ∪ₛ two x y) = B ∩ₛ P := by
        funext t; by_cases tx : t=x
        · subst t; simp [meet,bx]
        by_cases ty : t=y
        · subst t; simp [meet,by']
        simp [meet,join,two,tx,ty]
      rw [eq]; exact q

theorem getBlock {A B M : S α} (l : G.Loose A) (m : G.Best A M) (cl : G.Closed A B)
    {x : α} (bx : B x) :
    ∃ W, W ⊑ B ∧ W x ∧ G.Closed A W ∧ G.Closed A (B ∖ₛ W) ∧ G.c (W ∖ₛ M) ≤ 1 := by
  let W : S α := fun y => B y ∧ (y=x ∨ G.Linked A x y)
  have cw : G.Closed A W := by
    refine ⟨fun _ a => cl.1 a.1,?_⟩
    intro y z wy az yz
    have lk := G.linkedge (cl.1 wy.1) az yz
    refine ⟨cl.2 wy.1 az yz,?_⟩
    by_cases eq : z=x
    · exact Or.inl eq
    right; rcases wy.2 with ex | h
    · rw [← ex]; exact lk
    · exact G.linktrans l (cl.1 wy.1) h lk (Ne.symm eq)
  have cr : G.Closed A (B ∖ₛ W) := by
    refine ⟨fun _ a => cl.1 a.1,?_⟩
    intro y z ry az yz
    exact ⟨cl.2 ry.1 az yz,fun wz => ry.2 (cw.2 wz (cl.1 ry.1) (G.sym yz))⟩
  have eq : ∀ y z, (W ∖ₛ M) y → (W ∖ₛ M) z → y=z := by
    intro y z hy hz; apply Classical.byContradiction; intro ne
    have h : G.Linked A y z := by
      rcases hy.1.2 with ex|a <;> rcases hz.1.2 with ez|b
      · exact False.elim (ne (ex.trans ez.symm))
      · rw [ex]; exact b
      · rw [ez]; exact G.linksym a
      · exact G.linktrans l (cl.1 bx) (G.linksym a) b ne
    exact h _ m hy.2 hz.2
  refine ⟨W,fun _ r => r.1,⟨bx,Or.inl rfl⟩,cw,cr,?_⟩
  by_cases pos : 0 < G.c (W ∖ₛ M)
  · obtain ⟨y,r⟩ := G.somev pos
    rw [← G.onec y]; exact G.mono (fun z a => eq z y a r)
  · omega

/-- We charge b−2 units per exposed vertex, in doubled cardinalities. -/
def Budget (A M : S α) (b : Nat) (v : α) :=
    ∃ D, G.Dom (G.live A) D ∧ (b=2 → A v → D v) ∧
      2 * G.c D + (b-2)*G.c (A ∖ₛ M) ≤ G.c (A ∩ₛ M)

theorem singleBudget {W M : S α} {b : Nat} (lo : G.Low W b) (v : α)
    (ex : ∃ x, W x) (hole : G.c (W ∖ₛ M) ≤ 1) (mp : G.Covered (W ∩ₛ M)) : G.Budget W M b v := by
  obtain ⟨k,ev⟩ := G.ev mp
  have pc := G.part W M
  by_cases hi : 3 ≤ b
  · obtain ⟨D,h,c⟩ := G.generalOrder lo (by omega) ex
    refine ⟨D,fun _ a => h a.1,fun he => by omega,?_⟩
    have lim := Nat.mul_le_mul_left (b-2) hole
    rw [Nat.mul_one] at lim; omega
  have zs : (b-2)*G.c (W ∖ₛ M) = 0 := by rw [show b-2=0 from by omega]; simp
  by_cases f : b=2 ∧ W v
  · obtain ⟨D,h,dv,c⟩ := G.forceOne (f.1 ▸ lo : G.Low W 2) f.2
    exact ⟨D,fun _ a => h a.1,fun _ _ => dv,by omega⟩
  · obtain ⟨D,h,c⟩ := G.halfLive W
    have lb := G.mono (A:=G.live W) (B:=W) (fun _ a => a.1)
    exact ⟨D,h,fun e t => False.elim (f ⟨e,t⟩),by omega⟩

theorem counts {B W : S α} (M : S α) (s : W ⊑ B) :
    G.c ((B ∖ₛ W) ∩ₛ M) + G.c (W ∩ₛ M) = G.c (B ∩ₛ M) ∧
    G.c ((B ∖ₛ W) ∖ₛ M) + G.c (W ∖ₛ M) = G.c (B ∖ₛ M) := by
  have p : ∀ H : S α, G.c ((B ∖ₛ W) ∩ₛ H) + G.c (W ∩ₛ H) = G.c (B ∩ₛ H) := by
    intro H
    have eq : (B ∖ₛ W) ∩ₛ H = (B ∩ₛ H) ∖ₛ (W ∩ₛ H) := by
      funext t; apply propext
      exact ⟨fun a => ⟨⟨a.1.1,a.2⟩,fun b => a.1.2 b.1⟩,fun a => ⟨⟨a.1.1,fun b => a.2 ⟨b,a.1.2⟩⟩,a.1.2⟩⟩
    rw [eq]; exact G.sumdiff (fun _ a => ⟨s a.1,a.2⟩)
  exact ⟨p M,p (fun x => ¬M x)⟩

theorem combineBudget {A B W M : S α} {b : Nat} {v : α} (s : W ⊑ B) (cl : G.Closed A B)
    (cw : G.Closed A W) (cr : G.Closed A (B ∖ₛ W)) (w : G.Budget W M b v)
    (r : G.Budget (B ∖ₛ W) M b v) : G.Budget B M b v := by
  obtain ⟨D,d,dv,dc⟩ := w; obtain ⟨F,f,fv,fc⟩ := r
  refine ⟨D ∪ₛ F,?_,?_,?_⟩
  · intro x l
    obtain ⟨y,by',xy⟩ := l.2
    have live : G.live A x := ⟨cl.1 l.1,y,cl.1 by',xy⟩
    by_cases wx : W x
    · exact G.domL (d (G.liveClosed cw wx live))
    · exact G.domR (f (G.liveClosed cr ⟨l.1,wx⟩ live))
  · intro e bv; by_cases wv : W v
    · exact Or.inl (dv e wv)
    · exact Or.inr (fv e ⟨bv,wv⟩)
  · obtain ⟨p,q⟩ := G.counts M s
    rw [← p,← q,Nat.mul_add]
    have := G.bound D F; omega

theorem budget {A M : S α} {b : Nat} (lo : G.Low A b) (v : α)
    (l : G.Loose A) (m : G.Best A M) (B : S α) (cl : G.Closed A B) : G.Budget B M b v := by
  by_cases pos : 0 < G.c B
  · obtain ⟨x,bx⟩ := G.somev pos
    obtain ⟨W,s,wx,cw,cr,hole⟩ := G.getBlock l m cl bx
    have p := G.singleBudget (G.lowClosed lo cw) v ⟨x,wx⟩ hole (G.splitCover cw m.1 m.2.1)
    have := G.pos wx; have := G.sumdiff s
    exact G.combineBudget s cl cw cr p (budget lo v l m (B ∖ₛ W) cr)
  · have n : ∀ x, ¬ B x := fun _ h => pos (G.pos h)
    refine ⟨noneV,fun _ a => False.elim (n _ a.1),fun _ a => False.elim (n _ a),?_⟩
    rw [G.nilc,G.zero (A:=B ∖ₛ M) (fun _ a => n _ a.1)]; simp
termination_by G.c B
decreasing_by omega

end
end DMatch.Graph
