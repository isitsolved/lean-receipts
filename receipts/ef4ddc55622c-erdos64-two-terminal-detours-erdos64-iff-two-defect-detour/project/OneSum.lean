import AdjacentTerminals
import Mathlib.Data.Finite.Sum

open SimpleGraph SimpleGraph.Walk

namespace TerminalCycles

universe u
variable {V W Z : Type u}

abbrev ExceptRoot (b : W) := {y : W // y ≠ b}
abbrev WedgeVertex (V : Type u) {W : Type u} (b : W) := Sum V (ExceptRoot b)

def wedgeAdj (A : SimpleGraph V) (B : SimpleGraph W) (a : V) (b : W) :
    WedgeVertex V b → WedgeVertex V b → Prop
  | .inl x,.inl y => A.Adj x y
  | .inr x,.inr y => B.Adj x.val y.val
  | .inl x,.inr y => x=a ∧ B.Adj b y.val
  | .inr x,.inl y => y=a ∧ B.Adj x.val b

/-- The one-vertex union of two possibly different rooted graphs. -/
def wedge (A : SimpleGraph V) (B : SimpleGraph W) (a : V) (b : W) : SimpleGraph (WedgeVertex V b) where
  Adj := wedgeAdj A B a b
  symm := by
    rintro (x|x) (y|y) h
    · exact A.symm h
    · exact ⟨h.1,h.2.symm⟩
    · exact ⟨h.1,h.2.symm⟩
    · exact B.symm h
  loopless := by rintro (x|x); exact A.loopless x; exact B.loopless x.val

private def LH {b : W} : Set (WedgeVertex V b) := fun v => Sum.elim (fun _ => True) (fun _ => False) v
private def RH (a : V) {b : W} : Set (WedgeVertex V b) := fun v => Sum.elim (fun x => x=a) (fun _ => True) v
private def Lval (a : V) {b : W} : WedgeVertex V b → V := Sum.elim id (fun _ => a)
private def Rval {V : Type u} (b : W) : WedgeVertex V b → W := Sum.elim (fun _ => b) Subtype.val

variable (A : SimpleGraph V) (B : SimpleGraph W) (a : V) (b : W)

private def leftBack : (wedge A B a b).induce LH ↪g A where
  toFun := fun v => Lval a v.val
  inj' := by
    rintro ⟨x|x,hx⟩ ⟨y|y,hy⟩ h
    · exact Subtype.ext (congrArg Sum.inl h)
    · exact False.elim hy
    · exact False.elim hx
    · exact False.elim hx
  map_rel_iff' := by
    rintro ⟨x|x,hx⟩ ⟨y|y,hy⟩ <;> first | rfl | exact False.elim hx | exact False.elim hy

private def rightBack : (wedge A B a b).induce (RH a) ↪g B where
  toFun := fun v => Rval b v.val
  inj' := by
    rintro ⟨x|x,hx⟩ ⟨y|y,hy⟩ h
    · exact Subtype.ext (congrArg Sum.inl (Eq.trans hx (Eq.symm hy)))
    · exact (y.property h.symm).elim
    · exact (x.property h).elim
    · exact Subtype.ext (congrArg Sum.inr (Subtype.ext h))
  map_rel_iff' := by
    rintro ⟨x|x,hx⟩ ⟨y|y,hy⟩
    · change x=a at hx; change y=a at hy; subst x; subst y
      exact ⟨fun h => (B.loopless b h).elim,fun h => (A.loopless a h).elim⟩
    · exact ⟨fun h => ⟨hx,h⟩,fun h => h.2⟩
    · exact ⟨fun h => ⟨hy,h⟩,fun h => h.2⟩
    · rfl

private theorem left_closed {x y : WedgeVertex V b} (hx : x ∈ LH) (ne : x ≠ Sum.inl a)
    (edge : (wedge A B a b).Adj x y) : y ∈ LH := by
  cases x with
  | inr _ => exact False.elim hx
  | inl x => cases y with
    | inl _ => trivial
    | inr _ => exact (ne (congrArg Sum.inl edge.1)).elim

private theorem right_closed {x y : WedgeVertex V b} (hx : x ∈ RH a) (ne : x ≠ Sum.inl a)
    (edge : (wedge A B a b).Adj x y) : y ∈ RH a := by
  cases x with
  | inl x => exact (ne (congrArg Sum.inl hx)).elim
  | inr x => cases y with
    | inl _ => exact edge.1
    | inr _ => trivial

private theorem stays_off {K : SimpleGraph Z} (S : Set Z) (c : Z)
    (closed : ∀ {x y}, x ∈ S → x ≠ c → K.Adj x y → y ∈ S)
    {u v : Z} (p : K.Walk u v) (start : u ∈ S) (fresh : c ∉ p.support) :
    ∀ x ∈ p.support, x ∈ S := by
  induction p with
  | nil => simpa using start
  | @cons u w v e p ih =>
    have ne : u ≠ c := fun eq => fresh (eq ▸ (cons e p).start_mem_support)
    have next := closed start ne e
    have tail : c ∉ p.support := fun hc => fresh (List.mem_cons_of_mem u hc)
    simpa only [support_cons,List.forall_mem_cons] using And.intro start (ih next tail)

private theorem stays_to {K : SimpleGraph Z} (S : Set Z) (c : Z)
    (closed : ∀ {x y}, x ∈ S → x ≠ c → K.Adj x y → y ∈ S)
    {u v : Z} (p : K.Walk u v) (simple : p.IsPath) (start : u ∈ S) (finish : v=c) :
    ∀ x ∈ p.support, x ∈ S := by
  induction p with
  | nil => simpa using start
  | @cons u w v e p ih =>
    obtain ⟨good,fresh⟩ := (cons_isPath_iff _ _).mp simple
    have ne : u ≠ c := fun eq => fresh ((finish.trans eq.symm) ▸ p.end_mem_support)
    have next := closed start ne e
    simpa only [support_cons,List.forall_mem_cons] using And.intro start (ih good next finish)

private theorem local_path {X Y : Type u} {K : SimpleGraph X} {J : SimpleGraph Y}
    (S : Set X) (f : K.induce S ↪g J) {u v : X} (p : K.Walk u v) (simple : p.IsPath)
    (within : ∀ x ∈ p.support, x ∈ S) :
    ∃ q : J.Walk (f ⟨u,within u p.start_mem_support⟩) (f ⟨v,within v p.end_mem_support⟩),
      q.IsPath ∧ q.length = p.length := by
  let z := p.induce S within
  have good : z.IsPath := IsPath.of_map (f:=(Embedding.induce (G:=K) S).toHom)
    (by dsimp only [z]; rw [map_induce]; exact simple)
  exact ⟨z.map f.toHom,map_isPath_of_injective f.injective good,(length_map _ _).trans (induced_length p S within)⟩

private theorem local_cycle {X Y : Type u} {K : SimpleGraph X} {J : SimpleGraph Y}
    (S : Set X) (f : K.induce S ↪g J) {u : X} (p : K.Walk u u) (simple : p.IsCycle)
    (within : ∀ x ∈ p.support, x ∈ S) {k : ℕ} (hk : k ≥ 2) (len : p.length=2^k) : hasPowerCycle J := by
  let z := p.induce S within
  have good : z.IsCycle := (map_isCycle_iff_of_injective (f:=(Embedding.induce (G:=K) S).toHom)
    (Embedding.induce (G:=K) S).injective).mp (by dsimp only [z]; rw [map_induce]; exact simple)
  exact ⟨k,_,z.map f.toHom,hk,good.map f.injective,(length_map _ _).trans ((induced_length p S within).trans len)⟩

/-- A simple path from the interior of one side to the other splits into a
simple path to each root. The lengths add exactly. -/
theorem wedge_terminal_split (x : V) (y : ExceptRoot b)
    (p : (wedge A B a b).Walk (.inl x) (.inr y)) (simple : p.IsPath) :
    ∃ (l : A.Walk a x) (r : B.Walk b y.val), l.IsPath ∧ r.IsPath ∧ l.length+r.length=p.length := by
  classical
  have onpath : Sum.inl a ∈ p.support := by
    by_contra outside
    exact stays_off LH (.inl a) (left_closed A B a b) p trivial outside _ p.end_mem_support
  let l := p.takeUntil (.inl a) onpath
  let r := p.dropUntil (.inl a) onpath
  have hl := simple.takeUntil onpath
  have hr := simple.dropUntil onpath
  have left := stays_to LH (.inl a) (left_closed A B a b) l hl trivial rfl
  have right := stays_to (RH a) (.inl a) (right_closed A B a b) r.reverse hr.reverse trivial rfl
  obtain ⟨u,hu,lu⟩ := local_path _ (leftBack A B a b) l hl left
  obtain ⟨v,hv,lv⟩ := local_path _ (rightBack A B a b) r.reverse hr.reverse right
  have both : l.length+r.length=p.length := by rw [← length_append]; exact congrArg Walk.length (take_spec p onpath)
  refine ⟨u.reverse,v.reverse,hu.reverse,hv.reverse,?_⟩
  simp only [length_reverse] at lv ⊢
  omega


/-- Simple paths with both endpoints on the left can be read entirely in
that summand. An excursion into the other side would repeat the root. -/
theorem wedge_left_path {x y : V} (p : (wedge A B a b).Walk (.inl x) (.inl y)) (simple : p.IsPath) :
    ∃ q : A.Walk x y, q.IsPath ∧ q.length=p.length := by
  classical
  apply local_path LH (leftBack A B a b) p simple
  by_cases hit : Sum.inl a ∈ p.support
  · let l := p.takeUntil (.inl a) hit
    let r := p.dropUntil (.inl a) hit
    have hl := stays_to LH (.inl a) (left_closed A B a b) l (simple.takeUntil hit) trivial rfl
    have hr := stays_to LH (.inl a) (left_closed A B a b) r.reverse (simple.dropUntil hit).reverse trivial rfl
    intro v hv
    have eq : l.append r = p := take_spec p hit
    rw [← eq,mem_support_append_iff] at hv
    rcases hv with a'|b'
    · exact hl v a'
    · exact hr v (by simpa only [support_reverse,List.mem_reverse] using b')
  · exact stays_off LH (.inl a) (left_closed A B a b) p trivial hit

private theorem rooted_half {K : SimpleGraph Z} (S : Set Z) (c : Z)
    (closed : ∀ {x y}, x ∈ S → x ≠ c → K.Adj x y → y ∈ S)
    {v : Z} (e : K.Adj c v) (tail : K.Walk v c) (cycle : (cons e tail).IsCycle)
    (hub : c ∈ S) (first : v ∈ S) : ∀ x ∈ (cons e tail).support, x ∈ S := by
  have inside := stays_to S c closed tail ((cons_isCycle_iff _ _).mp cycle).1 first rfl
  simpa only [support_cons,List.forall_mem_cons] using And.intro hub inside

private theorem cycle_at_join (p : (wedge A B a b).Walk (.inl a) (.inl a)) (c : p.IsCycle)
    {k : ℕ} (hk : k ≥ 2) (len : p.length=2^k) : hasPowerCycle A ∨ hasPowerCycle B := by
  cases p with
  | nil => exact (c.ne_nil rfl).elim
  | @cons _ w _ e tail =>
    cases w with
    | inl x =>
      exact Or.inl (local_cycle LH (leftBack A B a b) _ c
        (rooted_half LH (.inl a) (left_closed A B a b) e tail c trivial trivial) hk len)
    | inr y =>
      exact Or.inr (local_cycle (RH a) (rightBack A B a b) _ c
        (rooted_half (RH a) (.inl a) (right_closed A B a b) e tail c rfl trivial) hk len)

/-- Every dyadic cycle in a one-vertex union lies entirely in one summand. -/
theorem wedge_cycle_from_side (yes : hasPowerCycle (wedge A B a b)) : hasPowerCycle A ∨ hasPowerCycle B := by
  classical
  obtain ⟨k,v,p,hk,c,len⟩ := yes
  by_cases hit : Sum.inl a ∈ p.support
  · have eq := (p.rotate_edges hit).perm.length_eq
    have same : (p.rotate hit).length = p.length := by simpa only [length_edges] using eq
    exact cycle_at_join A B a b _ (c.rotate hit) hk (same.trans len)
  · cases v with
    | inl x => exact Or.inl (local_cycle LH (leftBack A B a b) p c
        (stays_off LH (.inl a) (left_closed A B a b) p trivial hit) hk len)
    | inr y => exact Or.inr (local_cycle (RH a) (rightBack A B a b) p c
        (stays_off (RH a) (.inl a) (right_closed A B a b) p trivial hit) hk len)

end TerminalCycles
