import Mirror
namespace Orbit
noncomputable section
set_option linter.unusedVariables false
open Classical
variable {a b : Arc} {s t : Board} {x y z u v n m : Nat}
def Spin.undo (r : Spin s t) (i : Nat) := if h : i ∈ t then (r.pre h).choose else i
theorem Spin.right (r : Spin s t) (h : x ∈ t) : r.undo x ∈ s ∧ r.f (r.undo x)=x := by
  rw [Spin.undo,dif_pos h]
  exact (r.pre h).choose_spec
theorem Spin.left (r : Spin s t) (h : x ∈ s) : r.undo (r.f x)=x :=
  r.inj (r.right (r.mem h)).1 h (r.right (r.mem h)).2
def Spin.sym (r : Spin s t) : Spin t s where
  f := r.undo
  perm := bijPerm (fun _ h => (r.right h).1)
    (fun i a j b eq => by rw [← (r.right a).2,eq,(r.right b).2])
    (fun i h => ⟨_,r.mem h,r.left h⟩)
  pot := fun i => -r.pot (r.undo i)
  law := by
    intro i hi j hj
    have := r.law _ (r.right hi).1 _ (r.right hj).1
    rw [(r.right hi).2,(r.right hj).2] at this; omega

structure Carries (r : Spin s t) (a b : Arc) : Prop where
  src : Linear s a
  dst : Linear t b
  map : ∀ i ∈ s, ∀ j ∈ s, a i j ↔ b (r.f i) (r.f j)

variable {r : Spin s t}
theorem Carries.sym (h : Carries r a b) : Carries r.sym b a := by
  refine ⟨h.dst,h.src,?_⟩
  intro i hi j hj
  change _ ↔ a (r.undo i) (r.undo j)
  rw [h.map _ (r.right hi).1 _ (r.right hj).1,(r.right hi).2,(r.right hj).2]
theorem Carries.flip (h : Carries r a b) : Carries r (rev a) (rev b) :=
  ⟨h.src.flip,h.dst.flip,fun _ hi _ hj => h.map _ hj _ hi⟩
theorem Carries.walk (h : Carries r a b) (p : Walk a n x y) (hx : x ∈ s) :
    Walk b n (r.f x) (r.f y) := by
  induction p with
  | nil => constructor
  | cons t _ ih =>
    exact .cons ((h.map _ hx _ (h.src.mem t).2).mp t) (ih (h.src.mem t).2)
theorem Carries.stop (h : Carries r a b) (hx : x ∈ s) (p : EndAt a x) :
    EndAt b (r.f x) := by
  intro y u
  obtain ⟨z,hz,rfl⟩ := r.pre (h.dst.mem u).2
  exact p z ((h.map _ hx _ hz).mpr u)
theorem Carries.reflect (h : Carries r a b) (hx : x ∈ s) (p : Mirror a x y) :
    Mirror b (r.f x) (r.f y) := by
  obtain ⟨l,q,k,j,f,g,c,d,e,u⟩ := p
  have hl := c.flip.last h.src.flip hx
  exact ⟨_,_,k,j,h.flip.stop hl f,h.stop (d.last h.src hx) g,h.walk c hl,
    h.walk d hx,h.walk e hl,h.walk u (e.last h.src hl)⟩
theorem Carries.natural (h : Carries r a b) (hx : x ∈ s) :
    mirror b (r.f x) = r.f (mirror a x) := by
  rcases mirCases a x with p|⟨eq,np⟩
  · exact (h.reflect hx p).eq h.dst
  rcases mirCases b (r.f x) with q|⟨eq',_⟩
  · have v := h.sym.reflect (r.mem hx) q
    change Mirror a (r.undo (r.f x)) _ at v
    rw [r.left hx] at v; exact False.elim (np ⟨_,v⟩)
  · rw [eq,eq']
theorem Spin.edge_iff (r : Spin s t) (hx : x ∈ s) (hy : y ∈ s) :
    Edge t (r.f x) (r.f y) ↔ Edge s x y := by
  refine ⟨fun u => ?_,r.edge⟩
  have a := r.sym.edge u
  change Edge s (r.undo (r.f x)) (r.undo (r.f y)) at a
  rwa [r.left hx,r.left hy] at a
end
end Orbit
