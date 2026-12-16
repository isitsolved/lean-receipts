import Bundle
namespace Orbit
noncomputable section
open Cho Classical
set_option linter.unusedVariables false
variable {s t : Board} {b k : Bool} {z : Int} {r : Spin s t} {i j : Nat}

def transport (r : Spin s t) (p : Perm s) : Perm t where
  f := fun i => if i ∈ t then r.f (p.f (r.undo i)) else i
  off := by intro i hi; simp [hi]
  perm := by
    apply r.perm.symm.map _ |>.trans
    rw [List.map_map]
    have a (i : Nat) (hi : i ∈ s.l) :
        ((fun i => if i ∈ t then r.f (p.f (r.undo i)) else i) ∘ r.f) i = (r.f ∘ p.f) i := by
      simp [r.mem hi,r.left hi]
    rw [List.map_congr_left a,← List.map_map]; exact (p.perm.map r.f).trans r.perm
theorem transport_eq (r : Spin s t) (p : Perm s) : Links r p (transport r p) := by
  intro i hi; simp [transport,r.mem hi,r.left hi]
theorem Echo.unique {p : Paint s} {q u : Paint t} (a : Echo r p q) (b : Echo r p u) : q=u := by
  refine Paint.ext ?_ (a.1.symm.trans b.1)
  intro j hj; obtain ⟨i,hi,rfl⟩ := r.pre hj
  exact (a.2 i hi).trans (b.2 i hi).symm
theorem Links.incMap {p : Perm s} {q : Perm t} (a : Links r p q) :
    Links r (inc p) (inc q) := by
  intro i hi
  simp only [inc,Function.comp_apply,a i hi]
  exact (forth_ok (r.mem (p.mem hi))).out (r.edge (forth_ok (p.mem hi)))
theorem bundle_back {scope : Board → Int → Prop} (d : Solution scope)
    (hs : Can scope s b z k) (ht : Can scope t b z k) {p : CC s b z k} {q : CC t b z k}
    (h : Echo r p.val q.val) :
    Links r ((bundle d hs).g p).val ((bundle d ht).g q).val := by
  let a := (bundle d hs).g p
  have v := transport_eq r a.val
  let u : PP t b z k := ⟨transport r a.val,by rw [v.wt b,(moving_align v).gaps]; exact a.property⟩
  have e := bundle_nat d hs ht (p:=a) (q:=u) v
  unfold a at e; rw [Iso.fg] at e
  have eq : q=(bundle d ht).f u := Subtype.ext (h.unique e)
  rw [eq,Iso.gf]; exact v

def tuples (l : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => l.flatMap (fun i => (tuples l n).map (i :: ·))
theorem tuples_ok (l x : List Nat) (a : ∀ i ∈ x, i ∈ l) : x ∈ tuples l x.length := by
  induction x with
  | nil => simp [tuples]
  | cons i x ih =>
    exact List.mem_flatMap.mpr ⟨i,a _ (by simp),List.mem_map.mpr
      ⟨_,ih (fun _ h => a _ (by simp [h])),rfl⟩⟩
theorem finite_from {X Y : Type} (f : X → Y) (l : List Y)
    (inj : ∀ x y, f x=f y → x=y) (mem : ∀ x, f x ∈ l) : Nonempty (Pool X) := by
  let g (y : Y) := if h : ∃ x, f x=y then [(Classical.choose h)] else []
  refine ⟨⟨l.flatMap g,?_⟩⟩
  intro x; refine List.mem_flatMap.mpr ⟨f x,mem x,?_⟩
  have a : ∃ u, f u=f x := ⟨x,rfl⟩
  simp [g,a,inj _ _ a.choose_spec]
def ppPool (s : Board) (b : Bool) (z : Int) (k : Bool) : Pool (PP s b z k) :=
  Classical.choice (finite_from (fun x : PP s b z k => s.l.map x.val.f) (tuples s.l s.l.length)
    (by intro x y h; apply Subtype.ext; apply Perm.ext; exact List.map_inj_left.mp h)
    (by intro x; have a := tuples_ok s.l (s.l.map x.val.f) (fun _ h => x.val.perm.mem_iff.mp h)
        simpa using a))
end
end Orbit
