import Mathlib

namespace CubeCells

abbrev Pt := Fin 3 → ℚ
abbrev Sym := Equiv.Perm (Fin 3) × (Fin 3 → Bool)

def sign (b : Bool) : ℚ := if b then -1 else 1

def act (g : Sym) (x : Pt) (i : Fin 3) : ℚ := sign (g.2 i) * x (g.1 i)

def idSym : Sym := (Equiv.refl _, fun _ => false)

def comp (g h : Sym) : Sym :=
  (g.1.trans h.1, fun i => xor (g.2 i) (h.2 (g.1 i)))

def invSym (g : Sym) : Sym :=
  (g.1.symm, fun i => g.2 (g.1.symm i))

theorem act_id (x : Pt) : act idSym x = x := by ext i; simp [act,idSym,sign]

theorem act_comp (g h : Sym) (x : Pt) : act (comp g h) x = act g (act h x) := by
  ext i
  simp only [act,comp,Equiv.trans_apply]
  cases g.2 i <;> cases h.2 (g.1 i) <;> simp [sign]

theorem act_inv (g : Sym) (x : Pt) : act (invSym g) (act g x) = x := by
  ext i
  simp only [act,invSym,Equiv.apply_symm_apply]
  cases g.2 (g.1.symm i) <;> simp [sign]

theorem inv_act (g : Sym) (x : Pt) : act g (act (invSym g) x) = x := by
  ext i
  simp only [act,invSym,Equiv.symm_apply_apply]
  cases g.2 i <;> simp [sign]

theorem sym_card : Fintype.card Sym = 48 := by
  simp [Fintype.card_prod, Fintype.card_perm, Nat.factorial]

def Adj (x y : Pt) : Prop :=
  ∃ i, |y i-x i|=1 ∧ ∀k, k≠i → y k=x k

theorem adj_act (g : Sym) {x y : Pt} (h : Adj x y) : Adj (act g x) (act g y) := by
  obtain ⟨i,hi,hrest⟩ := h
  refine ⟨g.1.symm i, ?_, fun k hk => ?_⟩
  · simp only [act, Equiv.apply_symm_apply, ← mul_sub, abs_mul]
    cases g.2 (g.1.symm i) <;> simp [sign,hi]
  · have ht : g.1 k ≠ i := fun he => hk (g.1.eq_symm_apply.mpr he)
    simp only [act,hrest _ ht]

inductive Reach (S : Finset Pt) (x : Pt) : Pt → Prop
  | same : Reach S x x
  | step {y z : Pt} : Reach S x y → z∈S → Adj y z → Reach S x z

theorem Reach.mono {A B : Finset Pt} (h : A ⊆ B) {x y : Pt} (r : Reach A x y) : Reach B x y := by
  induction r with
  | same => exact .same
  | step _ hz ha ih => exact .step ih (h hz) ha

/-- Finite face-connected sets of cubic cell centers. Rational coordinates
allow translated coordinate origins. Unit face adjacency forces a single
translate of the integer lattice. -/
def Polycube (S : Finset Pt) : Prop := ∃ x∈S, ∀ y∈S, Reach S x y

def orbit (x : Pt) : Finset Pt := Finset.univ.image (fun g : Sym => act g x)

theorem mem_orbit {x y : Pt} : y∈orbit x ↔ ∃g : Sym, act g x=y := by simp [orbit]

theorem self_mem_orbit (x : Pt) : x∈orbit x :=
  mem_orbit.mpr ⟨idSym,act_id x⟩

theorem act_orbit_mem (g : Sym) {x y : Pt} (h : y∈orbit x) : act g y ∈ orbit x := by
  obtain ⟨k,rfl⟩ := mem_orbit.mp h
  exact mem_orbit.mpr ⟨comp g k,act_comp g k x⟩

theorem orbit_act (g : Sym) (x : Pt) : orbit (act g x) = orbit x := by
  ext y
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := mem_orbit.mp h
    exact act_orbit_mem k (mem_orbit.mpr ⟨g,rfl⟩)
  · intro h
    obtain ⟨k,rfl⟩ := mem_orbit.mp h
    refine mem_orbit.mpr ⟨comp k (invSym g),?_⟩
    rw [act_comp,act_inv]

def Full (S : Finset Pt) : Prop := ∀ g : Sym, ∀ x∈S, act g x∈S

def Free (x : Pt) : Prop := Function.Injective (fun g : Sym => act g x)

theorem card_orbit {x : Pt} (hx : Free x) : (orbit x).card = 48 := by
  rw [orbit,Finset.card_image_of_injective _ hx,Finset.card_univ,sym_card]

end CubeCells
