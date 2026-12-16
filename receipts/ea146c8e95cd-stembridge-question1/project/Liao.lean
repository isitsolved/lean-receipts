import Build
namespace Orbit
noncomputable section
open Cho Classical
set_option linter.unusedVariables false
variable {s t : Board} {z : Int} {r : Spin s t} {i j n : Nat}
def fiber (s : Board) (z : Int) : Iso (PP s false z false) (CC s false z false) :=
  bundle total (by intro; trivial)
def asP (p : Perm s) : PP s false (p.wt false) false := ⟨p,rfl,by simp [Allow]⟩
def asC (c : Paint s) : CC s false c.wt false := ⟨c,by simp [level,bonus,Allow]⟩
def encode (p : Perm s) := ((fiber s _).f (asP p)).val
def decode (c : Paint s) := ((fiber s _).g (asC c)).val
theorem encode_at (p : PP s false z false) : encode p.val=((fiber s z).f p).val := by
  obtain ⟨p,eq,h⟩ := p; subst z; rfl
theorem decode_at (c : CC s false z false) : decode c.val=((fiber s z).g c).val := by
  obtain ⟨c,eq,h⟩ := c
  simp [level,bonus] at eq; subst z; rfl
theorem recover (p : Perm s) : decode (encode p)=p := by
  rw [encode,decode_at,Iso.gf]; rfl
theorem onto (c : Paint s) : encode (decode c)=c := by
  rw [decode,encode_at,Iso.fg]; rfl
def phi (s : Board) : Iso (Perm s) (Paint s) := ⟨encode,decode,recover,onto⟩
theorem statistics (p : Perm s) :
    (encode p).wt=p.wt false ∧ freq s (encode p).w 0=(moving p).gaps ∧
    ∀ i j, Edge s i j → (encode p).des i j=p.dex false i j := by
  refine ⟨?_,?_,?_⟩
  · have := ((fiber s _).f (asP p)).property.1
    simpa [level,bonus,encode] using this
  · rw [← gapsFreq]; exact bundle_gaps total (fun _ => trivial) (asP p)
  · intro i j h; exact bundle_des total (fun _ => trivial) (asP p) h

theorem naturality {p : Perm s} {q : Perm t} (a : Links r p q) :
    Echo r (encode p) (encode q) := by
  let q' : PP t false (p.wt false) false := ⟨q,a.wt false,by simp [Allow]⟩
  change Echo r (encode (asP p).val) (encode q'.val)
  rw [encode_at,encode_at]
  exact bundle_nat total (fun _ => trivial) (fun _ => trivial) (p:=asP p) (q:=q') a

def board (n : Nat) : Board := ⟨List.range n,List.nodup_range⟩
@[simp] theorem site : i ∈ board n ↔ i<n := List.mem_range
def bar (p : Perm (board n)) (i : Nat) := if i < p.f i then p.f i else n + p.f i
theorem bar_lt (p : Perm (board n)) (a : i<n) : bar p i < 2*n := by
  have := site.mp (p.mem (site.mpr a)); unfold bar; split <;> omega
theorem bar_inj (p : Perm (board n)) (a : i<n) (b : j<n) (eq : bar p i=bar p j) : i=j := by
  have u := site.mp (p.mem (site.mpr a))
  have v := site.mp (p.mem (site.mpr b))
  apply p.inj (site.mpr a) (site.mpr b); unfold bar at eq; grind
theorem edge_adj (h : i+1<n) : Edge (board n) i (i+1) := by
  refine ⟨site.mpr (by omega),site.mpr h,?_⟩
  intro j hj; unfold e; grind
theorem dex_adj (p : Perm (board n)) (h : i+1<n) :
    p.dex false i (i+1)=e (bar p (i+1)) (bar p i) := by
  have u := site.mp (p.mem (site.mpr (show i<n by omega)))
  have v := site.mp (p.mem (site.mpr h))
  have ne : p.f i ≠ p.f (i+1) := fun eq => by have := p.inj (edge_adj h).1 (edge_adj h).2.1 eq; omega
  simp only [Perm.dex,Perm.cost,Bool.false_eq_true,if_false,e,bar]; grind
theorem question1 (p : Perm (board n)) :
    decode (encode p)=p ∧ (encode p).wt=p.wt false ∧
    freq (board n) (encode p).w 0=(moving p).gaps ∧
    ∀ i, i+1<n → ((encode p).w i > (encode p).w (i+1) ↔ bar p i > bar p (i+1)) := by
  obtain ⟨u,v,w⟩ := statistics p
  refine ⟨recover p,u,v,?_⟩
  intro i h
  have d := (w _ _ (edge_adj h)).trans (dex_adj p h)
  unfold Paint.des e at d; grind

def cyc (s : Board) : Spin s s := (turn s).sym
theorem cyc_f (h : i ∈ s) : (cyc s).f i=forth s i := by
  have a : back s ((cyc s).f i)=i := ((turn s).right h).2
  rw [← a,fb]
  exact congrArg (cyc s).f a
theorem equivariant (p : Perm s) :
    let q := transport (cyc s) p
    (encode q).f=(encode p).f ∧
    ∀ i ∈ s, q.f (forth s i)=forth s (p.f i) ∧ (encode q).w (forth s i)=(encode p).w i := by
  have a := transport_eq (cyc s) p
  have b := naturality a
  refine ⟨b.1.symm,?_⟩
  intro i hi
  rw [← cyc_f hi,← cyc_f (p.mem hi)]
  exact ⟨a _ hi,b.2 _ hi⟩
end
end Orbit
