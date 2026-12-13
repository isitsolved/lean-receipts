import M2Ready104
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable

/-!
# One real coordinate tuple per ordered pattern (draft)

Every physical vertex, including isolates, and every literal surviving
row-center has two real coordinates. No changing labels per test.
-/
namespace Erdos104.M2
open UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open scoped Classical
noncomputable section

abbrev TwoPoly := MvPolynomial (Fin 2) ℚ

theorem tests_countable : ∃ seq : ℕ → TwoPoly, Function.Surjective seq := by
  let : Countable TwoPoly := (show Function.Injective
    (AddMonoidAlgebra.coeff : TwoPoly → ((Fin 2 →₀ ℕ) →₀ ℚ))
    from AddMonoidAlgebra.coeff_injective).countable
  exact exists_surjective_nat TwoPoly

def shapeAt (x y z : Point104) : Fin 2 → ℝ :=
  ![dist x y ^ 2,dist x z ^ 2]

def avoid (seq : ℕ → TwoPoly) : Tests104 :=
  fun j x y z => ∀ i, i≤j → seq i ≠ 0 →
    MvPolynomial.aeval (shapeAt x y z) (seq i) ≠ 0

theorem avoid_mono (seq : ℕ → TwoPoly) (k l : ℕ) (kl : k≤l) (x y z : Point104)
    (h : avoid seq l x y z) : avoid seq k x y z :=
  fun i hki hi => h i (hki.trans kl) hi

abbrev Atom (q : Key) := Fin q.1 ⊕ ↥(edges q)
abbrev Addr (q : Key) := Atom q × Fin 2
abbrev Params104 (q : Key) := MvPolynomial (Addr q) ℚ
abbrev Raw104 (q : Key) := Addr q → ℝ

variable {q : Key}

def site (X : ℕ→Point104) (C : Row ℕ→Point104) : Atom q → Point104
  | .inl i => X i.val
  | .inr e => C e.val

def pack104 (q : Key) (X : ℕ→Point104) (C : Row ℕ→Point104) : Raw104 q :=
  fun a => if a.2=0 then (plane (site X C a.1)).1.re else (plane (site X C a.1)).1.im

def atAtom (t : Raw104 q) (a : Atom q) : Pt ℂ :=
  let z : ℂ := ⟨t (a,0), t (a,1)⟩
  (z,starRingEnd ℂ z)

theorem at_pack (X : ℕ→Point104) (C : Row ℕ→Point104) (a : Atom q) :
    atAtom (pack104 q X C) a = plane (site X C a) := by
  rfl

def atX (t : Raw104 q) (x : ℕ) : Pt ℂ :=
  if h : x<q.1 then atAtom t (.inl ⟨x,h⟩) else 0

def atC (t : Raw104 q) (e : Row ℕ) : Pt ℂ :=
  if h : e∈edges q then atAtom t (.inr ⟨e,h⟩) else 0

theorem atX_eq (t : Raw104 q) {x : ℕ} (h : x<q.1) :
    atX t x = atAtom t (.inl ⟨x,h⟩) := dif_pos h

theorem atC_eq (t : Raw104 q) (e : ↥(edges q)) :
    atC t e.val = atAtom t (.inr e) := dif_pos e.property

def square (a b : Atom q) : Params104 q :=
  (MvPolynomial.X (a,0) - MvPolynomial.X (b,0))^2 +
    (MvPolynomial.X (a,1) - MvPolynomial.X (b,1))^2

theorem eval_square (t : Raw104 q) (a b : Atom q) :
    MvPolynomial.aeval t (square a b) =
      Complex.normSq ((atAtom t a).1-(atAtom t b).1) := by
  simp only [square,map_add,map_mul,map_sub,MvPolynomial.aeval_X,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,pow_two]
  rfl

theorem chord_square (t : Raw104 q) (a b : Atom q) :
    A0.chord (atAtom t a) (atAtom t b) =
      ((MvPolynomial.aeval t (square a b) : ℝ) : ℂ) := by
  rw [eval_square]
  change ((atAtom t a).1 - (atAtom t b).1) *
      (starRingEnd ℂ (atAtom t a).1 - starRingEnd ℂ (atAtom t b).1) = _
  rw [←map_sub, Complex.mul_conj]

theorem square_zero (t : Raw104 q) (a b : Atom q) :
    MvPolynomial.aeval t (square a b) = 0 ↔ atAtom t a = atAtom t b := by
  rw [eval_square,Complex.normSq_eq_zero,sub_eq_zero]
  exact ⟨fun e => Prod.ext e (congrArg (starRingEnd ℂ) e),
    fun e => congrArg Prod.fst e⟩

theorem pack_square (X : ℕ→Point104) (C : Row ℕ→Point104) (a b : Atom q) :
    MvPolynomial.aeval (pack104 q X C) (square a b) =
      dist (site X C a) (site X C b) ^ 2 := by
  rw [eval_square,at_pack,at_pack,Complex.normSq_eq_norm_sq,←dist_eq_norm]
  let E := Complex.orthonormalBasisOneI.repr.symm
  exact congrArg (fun s : ℝ => s^2) (E.isometry.dist_eq _ _)

def pLoc (p : Proper q) (e : ↥(edges q)) : Atom q :=
  .inl ⟨e.val.1,p.ground _ (mem_edges.mp e.property) _ (.inl rfl)⟩

def qLoc (p : Proper q) (e : ↥(edges q)) : Atom q :=
  .inl ⟨e.val.2.1,p.ground _ (mem_edges.mp e.property) _ (.inr (.inl rfl))⟩

def rLoc (p : Proper q) (e : ↥(edges q)) : Atom q :=
  .inl ⟨e.val.2.2,p.ground _ (mem_edges.mp e.property) _ (.inr (.inr rfl))⟩

def pair (p : Proper q) (e : ↥(edges q)) : Fin 2 → Params104 q :=
  ![square (pLoc p e) (qLoc p e), square (pLoc p e) (rLoc p e)]

def third (p : Proper q) (e : ↥(edges q)) : Params104 q :=
  square (qLoc p e) (rLoc p e)

theorem pack_pair (X : ℕ→Point104) (C : Row ℕ→Point104)
    (p : Proper q) (e : ↥(edges q)) :
    (fun i => MvPolynomial.aeval (pack104 q X C) (pair p e i)) =
      shapeAt (X e.val.1) (X e.val.2.1) (X e.val.2.2) := by
  funext i
  have c : i=0 ∨ i=1 := by omega
  rcases c with rfl|rfl
  · exact pack_square X C (pLoc p e) (qLoc p e)
  · exact pack_square X C (pLoc p e) (rLoc p e)

theorem chords (t : Raw104 q) (p : Proper q) (e : ↥(edges q)) :
    A0.chord (atX t e.val.1) (atX t e.val.2.1) =
      ((MvPolynomial.aeval t (pair p e 0) : ℝ) : ℂ) ∧
    A0.chord (atX t e.val.1) (atX t e.val.2.2) =
      ((MvPolynomial.aeval t (pair p e 1) : ℝ) : ℂ) ∧
    A0.chord (atX t e.val.2.1) (atX t e.val.2.2) =
      ((MvPolynomial.aeval t (third p e) : ℝ) : ℂ) := by
  have l := p.ground _ (mem_edges.mp e.property)
  rw [atX_eq _ (l _ (.inl rfl)), atX_eq _ (l _ (.inr (.inl rfl))),
    atX_eq _ (l _ (.inr (.inr rfl)))]
  exact ⟨chord_square t (pLoc p e) (qLoc p e), chord_square t (pLoc p e) (rLoc p e),
    chord_square t (qLoc p e) (rLoc p e)⟩

/-- Algebraic tests on a *single* tuple. No genericity hypothesis for
unused slots is needed. Individual center and vertex inequality tests
are written as nonzero squared distances. -/
def Equations (q : Key) (t : Raw104 q) :=
  (∀ i j : Fin q.1, i≠j →
    MvPolynomial.aeval t (square (.inl i) (.inl j)) ≠ 0) ∧
  (∀ e f : ↥(edges q), e≠f →
    MvPolynomial.aeval t (square (.inr e) (.inr f)) ≠ 0) ∧
  (∀ e : ↥(edges q), ∀ i : Fin q.1, Has e.val i.val →
    MvPolynomial.aeval t (square (.inl i) (.inr e)) = 1)

theorem equations_pack {T : Tests104} {j : ℕ}
    {X : ℕ→Point104} {C : Row ℕ→Point104}
    (h : Backing q (accept T j) X C) : Equations q (pack104 q X C) := by
  constructor
  · intro i k ne eq
    have p := (square_zero _ _ _).mp eq
    rw [at_pack,at_pack] at p
    exact ne (Fin.ext (h.vertices i.val k.val i.isLt k.isLt (plane_injective p)))
  constructor
  · intro e f ne eq
    have p := (square_zero _ _ _).mp eq
    rw [at_pack,at_pack] at p
    exact ne (Subtype.ext (h.centers e.val (mem_edges.mp e.property)
      f.val (mem_edges.mp f.property) (plane_injective p)))
  intro e i hi
  rw [pack_square]
  obtain ⟨a,b,c,_⟩ := h.rows e.val (mem_edges.mp e.property)
  change dist (X i.val) (C e.val) ^ 2 = 1
  rcases hi with hx|hx|hx
  · rw [hx,a,one_pow]
  · rw [hx,b,one_pow]
  · rw [hx,c,one_pow]

theorem equations_actual {t : Raw104 q} (p : Proper q) (h : Equations q t) :
    A0.Physical (edges q) supp (points q) (atX t) (atC t) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj eq
    let a : Fin q.1 := ⟨i,Finset.mem_range.mp hi⟩
    let b : Fin q.1 := ⟨j,Finset.mem_range.mp hj⟩
    rw [atX_eq _ (Finset.mem_range.mp hi),atX_eq _ (Finset.mem_range.mp hj)] at eq
    by_contra bad
    exact h.1 a b (fun v => bad (congrArg Fin.val v)) ((square_zero _ _ _).mpr eq)
  · intro e he f hf eq
    let a : ↥(edges q) := ⟨e,he⟩
    let b : ↥(edges q) := ⟨f,hf⟩
    rw [atC_eq t a,atC_eq t b] at eq
    by_contra bad
    exact h.2.1 a b (fun v => bad (congrArg Subtype.val v)) ((square_zero _ _ _).mpr eq)
  · intro e he i hi
    let E : ↥(edges q) := ⟨e,he⟩
    have m := (mem_supp _ _).mp hi
    have ilt : i < q.1 := p.ground e (mem_edges.mp he) i m
    let I : Fin q.1 := ⟨i,ilt⟩
    rw [atX_eq t ilt, atC_eq t E]
    change A0.chord (atAtom t (.inl I)) (atAtom t (.inr E)) = 1
    rw [chord_square,h.2.2 E I m,Complex.ofReal_one]

theorem read_real {t : Raw104 q} (p : Proper q) (h : Equations q t)
    (z : ∀ e : ↥(edges q), AlgebraicIndependent ℚ
      (fun i => ((MvPolynomial.aeval t (pair p e i) : ℝ) : ℂ))) :
    RealTable (points q) (edges q) (atX t) (atC t) := by
  refine ⟨equations_actual p h,ordered_shape q (atX t) ?_,?_,?_⟩
  · intro e he
    let E : ↥(edges q) := ⟨e,mem_edges.mpr he⟩
    have v := z E
    have eq : ![A0.chord (atX t e.1) (atX t e.2.1),A0.chord (atX t e.1) (atX t e.2.2)] =
        (fun i => ((MvPolynomial.aeval t (pair p E i) : ℝ) : ℂ)) := by
      funext i
      have two : i=0 ∨ i=1 := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
      rcases two with rfl|rfl
      · exact (chords t p E).1
      · exact (chords t p E).2.1
    rw [eq]
    exact v
  · intro i hi
    rw [atX_eq _ (Finset.mem_range.mp hi)]
    rfl
  · intro e he
    rw [atC_eq t ⟨e,he⟩]
    rfl

end
end Erdos104.M2
