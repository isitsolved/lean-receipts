import PlanarTreewidth.Part09

/-!
# Radial distances and balanced divisions
-/

set_option linter.unusedSectionVars false

-- Planar.RadialDepth
section
/-!
# Breadth-first distances for an arbitrary set of roots

Give unreachable vertices the value one above the number of edges.
The finite range and the step recurrence also characterize the
numbers without any choice of parent edges.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq E] {n m r h : ℕ} {k d : X → ℕ}
open scoped Classical in
noncomputable def depth (A : Arcs E X) (F : Finset E) (U : Finset X) (x : X) :=
  if h : ∃ n, A.Near F U n x then Nat.find h else F.card + 1

omit [DecidableEq E] in
lemma Near.cap (h : A.Near F U n x) : A.Near F U F.card x :=
  let ⟨y,hy,S,hs,hh,_⟩ := h
  ⟨y,hy,S,hs,hh,card_le_card hs⟩

omit [DecidableEq E] in
lemma Near.depth_le_bound (h : A.Near F U n x) : A.depth F U x ≤ n := by
  classical
  have hh : ∃ m, A.Near F U m x := ⟨n,h⟩
  rw [depth,dif_pos hh]
  exact Nat.find_min' hh h

omit [DecidableEq E] in
lemma Near.best (h : A.Near F U n x) : A.Near F U (A.depth F U x) x := by
  classical
  have hh : ∃ m, A.Near F U m x := ⟨n,h⟩
  rw [depth,dif_pos hh]
  exact Nat.find_spec hh

omit [DecidableEq E] in
lemma depth_le (A : Arcs E X) (F : Finset E) (U : Finset X) (x : X) :
    A.depth F U x ≤ F.card + 1 := by
  classical
  by_cases hh : ∃ m, A.Near F U m x
  · obtain ⟨n,hn⟩ := hh
    exact le_trans hn.cap.depth_le_bound (Nat.le_succ _)
  rw [depth,dif_neg hh]

omit [DecidableEq E] in
lemma near_iff_depth : A.Near F U n x ↔ A.depth F U x ≤ n ∧ A.depth F U x ≤ F.card := by
  constructor
  · exact fun h => ⟨h.depth_le_bound,h.cap.depth_le_bound⟩
  rintro ⟨h,g⟩
  by_cases hh : ∃ m, A.Near F U m x
  · obtain ⟨m,hm⟩ := hh
    exact hm.best.inc h
  classical
  rw [depth,dif_neg hh] at g
  omega

omit [DecidableEq E] in
lemma depth_zero : A.depth F U x = 0 ↔ x ∈ U := by
  constructor
  · intro he
    have hh : A.Near F U 0 x := near_iff_depth.mpr (by rw [he]; omega)
    obtain ⟨y,hy,hg⟩ := near_iff_close.mp hh
    exact hg.zero.symm ▸ hy
  exact fun hx => Nat.eq_zero_of_le_zero (Near.self A F 0 hx).depth_le_bound

lemma Step.lipschitz (he : A.Step e x y) (hf : e ∈ F) (U : Finset X) :
    A.depth F U x ≤ A.depth F U y + 1 := by
  by_cases hh : A.depth F U y ≤ F.card
  · have hg := near_iff_depth.mpr ⟨le_rfl,hh⟩
    exact ((he.close hf).near hg).depth_le_bound.trans (by omega)
  exact (A.depth_le F U x).trans (by omega)

omit [DecidableEq E] in
lemma near_zero : A.Near F U 0 x ↔ x ∈ U := by
  rw [near_iff_depth,← depth_zero (A := A) (F := F)]
  omega

lemma near_succ : A.Near F U (n+1) x ↔
    x ∈ U ∨ ∃ e ∈ F, ∃ y, A.Step e x y ∧ A.Near F U n y := by
  constructor
  · intro h
    by_cases hn : x ∈ U
    · exact .inl hn
    obtain ⟨e,he,y,hs,m,hm,hg⟩ := h.step hn
    exact .inr ⟨e,he,y,hs,hg.inc (by omega)⟩
  rintro (hx|⟨e,he,y,hs,hg⟩)
  · exact Near.self _ _ _ hx
  rw [Nat.add_comm n]
  exact (hs.close he).near hg

lemma Connected.depth [Fintype E] [DecidableEq X] (g : A.Connected) (z x : X) :
    A.Near univ {z} (A.depth univ {z} x) x := by
  obtain ⟨S,hs,hh⟩ := (g.linked x z).stroke
  exact (show A.Near univ {z} S.card x from ⟨z,mem_singleton_self _,S,hs,hh,le_rfl⟩).best

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialWave
section
/-!
# Breadth-first forests inside a union of balls

Any choice of one edge decreasing the distance at each nonroot is
valid. The proof only asks for such an edge at reachable vertices.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq E] {n m r h : ℕ} {k d : X → ℕ}
variable [DecidableEq X] [Fintype X] {p : X → E}
open scoped Classical in
noncomputable def wave (A : Arcs E X) (F : Finset E) (U : Finset X) (r : ℕ) :=
  univ.filter (A.Near F U r)

omit [DecidableEq E] [DecidableEq X] in
lemma mem_wave : x ∈ A.wave F U r ↔ A.Near F U r x := by
  classical
  simp [wave]

def Points (A : Arcs E X) (F : Finset E) (U : Finset X) (p : X → E) :=
  ∀ x, A.Near F U F.card x → x ∉ U →
    p x ∈ F ∧ ∃ y, A.Step (p x) x y ∧ A.depth F U y < A.depth F U x

omit [DecidableEq X] [Fintype X] in
lemma parents_exist [Nonempty E] (A : Arcs E X) (F : Finset E) (U : Finset X) :
    ∃ p, A.Points F U p := by
  classical
  have hh (x : X) : ∃ e : E, A.Near F U F.card x → x ∉ U →
      e ∈ F ∧ ∃ y, A.Step e x y ∧ A.depth F U y < A.depth F U x := by
    by_cases h : A.Near F U F.card x ∧ x ∉ U
    · obtain ⟨e,he,y,hs,n,hn,hg⟩ := h.1.best.step h.2
      exact ⟨e,fun _ _ => ⟨he,y,hs,hg.depth_le_bound.trans_lt hn⟩⟩
    exact ⟨Classical.choice ‹Nonempty E›,fun hn hx => (h ⟨hn,hx⟩).elim⟩
  choose p hp using hh
  exact ⟨p,hp⟩

omit [DecidableEq E] [DecidableEq X] in
lemma wave_roots (A : Arcs E X) (F : Finset E) (U : Finset X) (r : ℕ) :
    U ⊆ A.wave F U r := fun _ hx => mem_wave.mpr (Near.self _ _ _ hx)

omit [DecidableEq X] [DecidableEq E] in
lemma Points.routes (h : A.Points F U p) (r : ℕ) :
    A.Routing F (A.wave F U r) U (A.depth F U) p := by
  refine ⟨fun x hx hn => (h x (mem_wave.mp hx).cap hn).1,?_⟩
  intro x hx hn
  obtain ⟨y,hs,hh⟩ := (h x (mem_wave.mp hx).cap hn).2
  obtain ⟨h₁,h₂⟩ := near_iff_depth.mp (mem_wave.mp hx)
  exact ⟨y,mem_wave.mpr (near_iff_depth.mpr ⟨hh.le.trans h₁,hh.le.trans h₂⟩),hh,hs⟩

omit [Fintype X] in
lemma Routing.internal (h : A.Routing F V U d p) : A.EndsIn (parents p V U) V := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  obtain ⟨y,hy,_,hh⟩ := h.step _ hx hn
  rcases hh with ⟨ht,hh⟩|⟨ht,hh⟩ <;> simp [ht,hh,hx,hy]

omit [DecidableEq X] in
lemma Close.chain (h : A.Close F n x y) (hy : y ∈ U) (hn : n ≤ r)
    (hg : ∀ e ∈ F, A.tail e ∈ A.wave F U r → A.head e ∈ A.wave F U r → e ∈ H) :
    A.Linked H x y := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hxy : x = y
    · subst x
      exact Linked.refl _ _ _
    obtain ⟨e,he,z,hz,t,ht,hg'⟩ := h.step hxy
    have hx : x ∈ A.wave F U r := mem_wave.mpr (near_iff_close.mpr ⟨y,hy,h.inc hn⟩)
    have hz' : z ∈ A.wave F U r :=
      mem_wave.mpr (near_iff_close.mpr ⟨y,hy,hg'.inc (ht.le.trans hn)⟩)
    have hh := ih t ht hg' (ht.le.trans hn)
    refine Linked.trans ?_ hh
    rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Linked.edge _ (hg e he hx hz')
    exact (Linked.edge _ (hg e he hz' hx)).symm

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialAdded
section
/-!
# Marking the edge endpoints of a forest extension

The extra forest edges are used only to prove that suitable marks
exist. Once their endpoints are marked they do not occur inside any
of the remaining packets.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] {L O J : Finset E} {f : E}
variable [Fintype X] {P Z Q R : Finset X} [DecidableEq E]
variable {m r : ℕ} {a : Y}
variable {k : Y → ℕ} {D : Type*} {d : D → X} {P' : Finset D}
def caps (A : Arcs E X) (L : Finset E) :=
  L.image A.tail ∪ L.image A.head

omit [Fintype E] [Fintype X] [DecidableEq E] in
lemma cap_card (A : Arcs E X) (L : Finset E) :
    (A.caps L).card ≤ 2*L.card := by
  rw [two_mul,caps]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

omit [Fintype E] [Fintype X] [DecidableEq E] in
lemma caps_marked (hh : A.caps L ⊆ Z) (hd : Disjoint U Z) (he : e ∈ L) :
    A.tail e ∉ U ∧ A.head e ∉ U := by
  exact ⟨disjoint_right.mp hd (hh (mem_union_left _ (mem_image_of_mem _ he))),
    disjoint_right.mp hd (hh (mem_union_right _ (mem_image_of_mem _ he)))⟩

lemma Residue.extend (h : A.Residue Fᶜ U Q) (ht : F ⊆ T)
    (hi : A.caps (T \ F) ⊆ Z) (hd : Disjoint U Z) : A.Residue Tᶜ U Q := by
  have he : A.internalEdges Tᶜ U = A.internalEdges Fᶜ U := by
    ext e
    rw [mem_inside,mem_inside,mem_compl,mem_compl]
    constructor
    · exact fun ⟨hn,hh⟩ => ⟨fun h => hn (ht h),hh⟩
    exact fun ⟨hn,hx,hy⟩ =>
      ⟨fun he => (caps_marked hi hd (mem_sdiff.mpr ⟨he,hn⟩)).1 hx,hx,hy⟩
  unfold Residue
  rw [he]
  exact h

lemma Residue.exits (h : A.Residue Fᶜ U Q) (ht : F ⊆ T)
    (hi : A.caps (T \ F) ⊆ Z) (hu : A.Unpinned O Z U)
    (g : A.Skeleton Tᶜ O) (hp : A.Filled Tᶜ P Z) : (A.border Q \ F).card ≤ 2 := by
  have hh : A.border Q \ F ⊆ A.border Q ∩ Tᶜ := by
    intro e he
    obtain ⟨hc,hn⟩ := mem_sdiff.mp he
    refine mem_inter.mpr ⟨hc,mem_compl.mpr (fun he => ?_)⟩
    obtain ⟨ha,hb⟩ := caps_marked hi hu.disj (mem_sdiff.mpr ⟨he,hn⟩)
    exact mem_border.mp hc (iff_of_false (fun hx => ha (h.sub hx)) (fun hx => hb (h.sub hx)))
  exact (card_le_card hh).trans ((h.extend ht hi hu.disj).two g hu hp)

def Light (A : Arcs E X) (J : Finset E) (U : Finset X) (d : D → X) (P' : Finset D) :=
  ∀ Q, A.Residue J U Q → 2 * (P'.filter fun t => d t ∈ Q).card ≤ P'.card

def markBound (b : ℕ) := b + b * (b * b)

lemma markBound_mono {b c : ℕ} (h : b ≤ c) : markBound b ≤ markBound c :=
  Nat.add_le_add h (Nat.mul_le_mul h (Nat.mul_le_mul h h))

theorem Skeleton.mark [Nonempty X] (g : A.Skeleton Tᶜ O) (ht : F ⊆ T)
    (P : Finset X) (d : D → X) (P' : Finset D) :
    ∃ Z, P ⊆ Z ∧ Z.card ≤ markBound (P.card + 2 * (T \ F).card + 1) ∧
      ∀ U, A.Unpinned O Z U →
      (∀ Q, A.Residue Fᶜ U Q → (A.border Q \ F).card ≤ 2) ∧ A.Light Fᶜ U d P' := by
  obtain ⟨x,hx⟩ := g.one.center d P'
  let P₀ := insert x (P ∪ A.caps (T \ F))
  obtain ⟨Z,hz,hs⟩ := g.one.fill P₀
  have hh : P ∪ A.caps (T \ F) ⊆ Z := (subset_insert _ _).trans hz.keeps
  have hi : A.caps (T \ F) ⊆ Z := subset_union_right.trans hh
  refine ⟨Z,subset_union_left.trans hh,hs.trans (markBound_mono ?_),?_⟩
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_left (A.cap_card _) _)) _)
  intro U hu
  exact ⟨fun _ h => h.exits ht hi hu g hz,fun _ h =>
    (h.extend ht hi hu.disj).mass g hu d P' (hz.keeps (mem_insert_self _ _)) hx⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.TreeRadial
section
/-!
# An executable balance test

The walk table uses only the signed numbers of crossings modulo the
total candidate mass. The correctness proof uses orthogonality and
Euler's equality, so it needs no extraction of a simple cycle from
the walk and no topological separation oracle.
-/

namespace Planar.Tree.Radial

open Arcs SimpleGraph

variable {V E α ρ : Type*} [Fintype E] [DecidableEq E] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {R : I.Representatives}
    {A : Arcs E α} {B : Arcs E ρ} {L : List E} {W : Finset V}
    {K : ℕ} {ord : Finset α → ℕ}

omit [Fintype α] in
lemma mass_sum (R : I.Representatives) (W : Finset V) (U : Finset α) :
    (∑ v ∈ W, Arcs.bit U (R.site v)) = (R.mass W U : ℤ) := by
  simp [Arcs.bit, Incidence.Representatives.mass, Incidence.Representatives.represented]

lemma residue (h : A.Connected) (he : ∀ e, e ∈ L) (R : I.Representatives)
    (x : α) (W : Finset V) (U : Finset α) :
    pair (A.cut U) (A.weights L x W R.site) ≡ (R.mass W U : ℤ) [ZMOD (W.card : ℤ)] := by
  rw [cut, h.telescope he, Finset.sum_sub_distrib, mass_sum, Finset.sum_const,
    nsmul_eq_mul]
  exact Int.modEq_iff_add_fac.mpr ⟨_, (sub_add_cancel _ _).symm⟩

lemma balanced_iff_cuts (h : A.Connected) (he : ∀ e, e ∈ L)
    (ho : ∀ U, size (A.cut U) = 2 * ord U) (x : α) :
    A.CutGood (A.weights L x W R.site) W.card K ↔ R.Balanced ord (K / 2) W := by
  constructor
  · intro hg U hu
    have hm := hg U (by rw [ho]; omega)
    rw [ho] at hm
    exact (near_mass (R.mass_add_compl W U)).mp ((hm).congr (residue h he R x W U))
  · intro hb U hu
    rw [ho] at hu ⊢
    have hm := (near_mass (R.mass_add_compl W U)).mpr (hb U (by omega))
    exact hm.congr (residue h he R x W U).symm

variable [Fintype ρ] [DecidableEq ρ]

def balance (A : Arcs E α) (B : Arcs E ρ) (L : List E) (x : α)
    (R : I.Representatives) (K : ℕ) (W : Finset V) : Bool :=
  B.test (A.weights L x W R.site) W.card K

theorem balance_iff [Nonempty ρ] (h : A.Dual B) (he : ∀ e, e ∈ L)
    (ho : ∀ U, size (A.cut U) = 2 * ord U) (x : α) (hw : 0 < W.card) :
    balance A B L x R K W = true ↔ R.Balanced ord (K / 2) W := by
  let _ : Nonempty α := ⟨x⟩
  exact (h.test_iff hw).trans (balanced_iff_cuts h.left he ho x)

end Planar.Tree.Radial
end

-- Planar.RotationSheets
section
/-!
# Parity on a plane rotation system

A two-sheet lift that splits every vertex, edge and face must split
every connected component. Thus whenever a binary label change can
be integrated separately around each vertex and each edge, and cancels
across a face step, it can also be integrated simultaneously.
-/

namespace Planar.Rotation
open Equiv

namespace Sheets

variable {D : Type}

/-- Keep the same base permutation, optionally exchanging two copies
at each step. -/
def lift (π : Perm D) (t : D → Bool) : Perm (D × Bool) where
  toFun p := (π p.1, p.2 ^^ t p.1)
  invFun p := (π⁻¹ p.1, p.2 ^^ t (π⁻¹ p.1))
  left_inv := by
    rintro ⟨x,b⟩
    simp [perm_inv_apply_self]
  right_inv := by
    rintro ⟨x,b⟩
    simp

theorem lift_apply (π : Perm D) (t : D → Bool) (x : D) (b : Bool) :
    lift π t (x,b) = (π x,b ^^ t x) := rfl

theorem lower [Fintype D] {π : Perm D} {t : D → Bool} (c : D → Bool)
    (hc : ∀ a, c (π a) = (c a ^^ t a)) :
    2 * cyc π ≤ cyc (lift π t) := by
  classical
  let f : D × Bool → Bool × Quotient (orb π) :=
    fun z => (z.2 ^^ c z.1, Quotient.mk _ z.1)
  have he : ∀ a, f (lift π t a) = f a := by
    rintro ⟨x,b⟩
    rw [lift_apply]
    apply Prod.ext
    · change ((b ^^ t x) ^^ c (π x)) = (b ^^ c x)
      rw [hc]
      cases b <;> cases t x <;> cases c x <;> rfl
    · exact Quotient.sound (orb_apply π x)
  have hs : Function.Surjective f := by
    rintro ⟨b,q⟩
    induction q using Quotient.inductionOn with
    | _ a =>
      refine ⟨(a,b ^^ c a),?_⟩
      change ((b ^^ c a) ^^ c a, _) = _
      simp
  let g : Quotient (orb (lift π t)) → Bool × Quotient (orb π) :=
    Quotient.lift f (orb_const he)
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨a,rfl⟩ := hs z
    exact ⟨Quotient.mk _ a,rfl⟩
  have hh := Nat.card_le_card_of_surjective g hg
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hh
  exact hh

variable {σ α : Perm D} {t : D → Bool}

theorem face (hs : ∀ a, t (α a) = t a) (σ : Perm D) :
    lift σ t * lift α t = lift (σ * α) (fun _ => false) := by
  apply Perm.ext
  rintro ⟨x,b⟩
  rw [Perm.mul_apply,lift_apply,lift_apply,lift_apply,Perm.mul_apply,hs]
  simp

/-- Each component upstairs projects onto an entire base component. -/
theorem lift_conn (t : D → Bool) (x y : D) (h : conn σ α x y) (b : Bool) :
    ∃ c, conn (lift σ t) (lift α t) (x,b) (y,c) := by
  let R := conn (lift σ t) (lift α t)
  let f (z : D) := {q : Quotient R | ∃ d : Bool, Quotient.mk R (z,d) = q}
  have eq (π : Perm D) (hp : ∀ a, R (lift π t a) a) (z : D) : f (π z) = f z := by
    apply Set.ext
    intro q
    constructor
    · rintro ⟨d,rfl⟩
      refine ⟨d ^^ t z, Quotient.sound (R.symm ?_)⟩
      simpa only [lift_apply, Bool.xor_self, Bool.xor_assoc, Bool.xor_false] using
        hp (z,d ^^ t z)
    · rintro ⟨d,rfl⟩
      exact ⟨d ^^ t z, Quotient.sound (hp (z,d))⟩
  have he : f x = f y := by
    refine closure_orbit_le (t := Setoid.ker f) ?_ x y h
    rintro g (rfl|rfl) z
    · exact eq g (vert_in_conn _ _) z
    · exact eq g (edge_in_conn _ _) z
  have hm : Quotient.mk R (x,b) ∈ f y := he ▸ (show Quotient.mk R (x,b) ∈ f x from ⟨_,rfl⟩)
  obtain ⟨c,hc⟩ := hm
  exact ⟨c,Quotient.exact hc.symm⟩

theorem twice [Fintype D] (h : Flat σ α) (ht : ∀ a, t (α a) = t a)
    (u v : D → Bool) (hu : ∀ a, u (σ a) = (u a ^^ t a))
    (hv : ∀ a, v (α a) = (v a ^^ t a)) :
    2 * comps σ α ≤ comps (lift σ t) (lift α t) := by
  classical
  have he := euler_ineq (lift σ t) (lift α t)
  rw [face ht,Fintype.card_prod,Fintype.card_bool] at he
  have hv₁ := lower u hu
  have hv₂ := lower v hv
  have hf := lower (π := σ * α) (t := fun _ => false) (fun _ => false) (fun _ => rfl)
  unfold Flat at h
  omega

theorem root_connected (σ α : Perm D) (a : D) :
    conn σ α a (Quotient.mk (conn σ α) a).out :=
  Quotient.exact (Quotient.out_eq _).symm

theorem flip_conn {x y : D × Bool} (h : conn (lift σ t) (lift α t) x y) :
    conn (lift σ t) (lift α t) (x.1,!x.2) (y.1,!y.2) := by
  let f (z : D × Bool) := (z.1,!z.2)
  have he (π : Perm D) (z : D × Bool) : f (lift π t z) = lift π t (f z) := by
    rcases z with ⟨a,b⟩
    change (π a,!(b ^^ t a)) = (π a,(!b) ^^ t a)
    cases b <;> cases t a <;> rfl
  exact conn_map (he σ) (he α) _ _ h

theorem integrate [Fintype D]
    (h : 2 * comps σ α ≤ comps (lift σ t) (lift α t)) :
    ∃ c : D → Bool, (∀ a, c (σ a) = (c a ^^ t a)) ∧ ∀ a, c (α a) = (c a ^^ t a) := by
  classical
  let r := conn σ α
  let R := conn (lift σ t) (lift α t)
  let f : Bool × Quotient r → Quotient R :=
    fun z => Quotient.mk R (z.2.out,z.1)
  have hs : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | _ z =>
      rcases z with ⟨a,b⟩
      obtain ⟨i,hi⟩ := lift_conn t _ _ (root_connected σ α a) b
      exact ⟨(i,Quotient.mk r a), Quotient.sound (R.symm hi)⟩
  have hj : Function.Injective f := by
    have hl := Nat.card_le_card_of_surjective f hs
    have hu : Nat.card (Bool × Quotient r) ≤ Nat.card (Quotient R) := by
      rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]
      exact h
    exact ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hs,le_antisymm hu hl⟩).1
  choose c hc using fun a => lift_conn t _ _ (root_connected σ α a) false
  have he (a : D) (b : Bool) :
      Quotient.mk R (a,b) = f (c a ^^ b,Quotient.mk r a) := by
    apply Quotient.sound
    cases b
    · simpa only [Bool.xor_false] using hc a
    · simpa using flip_conn (hc a)
  have hstep (π : Perm D) (hk : ∀ a, R (lift π t a) a) (a : D) :
      c (π a) = (c a ^^ t a) := by
    have hp : Quotient.mk R (π a, t a) = Quotient.mk R (a,false) := by
      apply Quotient.sound
      simpa only [lift_apply,Bool.false_xor] using hk (a,false)
    rw [he,he] at hp
    have hq : (c (π a) ^^ t a) = (c a ^^ false) := congrArg Prod.fst (hj hp)
    cases ht : t a <;> simp [ht] at hq ⊢ <;> simp [← hq]
  exact ⟨c,hstep σ (vert_in_conn _ _),hstep α (edge_in_conn _ _)⟩

end Sheets
end Planar.Rotation
end

-- Planar.RotationArc
section
/-!
# Intervals of a vertex rotation

The natural-power and orbit separation arguments below are adapted
from Tom C. van der Zanden, PlanarTw2/PartI/PermTools.lean. A transposition
of two successors splits a vertex into its two arcs. This supplies a
binary local potential at a vertex crossed by a cycle.
-/

namespace Planar.Rotation
open Equiv

section Powers

variable {D : Type} [Finite D]

/-- Orbits of a permutation of a finite set, via natural powers. -/
lemma orb_iff_nat (g : Perm D) (a b : D) : orb g a b ↔ ∃ n : ℕ, (g ^ n) b = a := by
  rw [orbitRel_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hpos : 0 < orderOf g := orderOf_pos g
    refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hpos.ne')),
      zpow_mod_orderOf, hk]
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [zpow_natCast, hn]⟩

variable [DecidableEq D]

omit [Finite D] in
/-- If `y = π^k x ≠ x`, then `x` and `y` lie in different orbits of `(x y) · π`. -/
lemma not_orb_swap_mul (π : Perm D) {x y : D} (hxy : x ≠ y) (h : ∃ k : ℕ, (π ^ k) x = y) :
    ¬ ∃ n : ℕ, ((swap x y * π) ^ n) x = y := by
  classical
  set k₀ := Nat.find h
  have hk₀ : (π ^ k₀) x = y := Nat.find_spec h
  have hmin : ∀ j < k₀, (π ^ j) x ≠ y := fun j hj => Nat.find_min h hj
  have hk₀0 : k₀ ≠ 0 := by
    intro h0; rw [h0, pow_zero, Perm.one_apply] at hk₀; exact hxy hk₀
  let S : D → Prop := fun z => ∃ j < k₀, (π ^ j) x = z
  have hS : ∀ z, S z → S ((swap x y * π) z) := by
    rintro z ⟨j, hj, rfl⟩
    rw [Perm.mul_apply, ← Perm.mul_apply π, ← pow_succ']
    by_cases hj1 : j + 1 = k₀
    · rw [hj1, hk₀, swap_apply_right]
      exact ⟨0, Nat.pos_of_ne_zero hk₀0, by simp⟩
    · have hne_y : (π ^ (j + 1)) x ≠ y := hmin _ (by omega)
      have hne_x : (π ^ (j + 1)) x ≠ x := by
        intro hx
        apply hmin (k₀ - (j + 1)) (by omega)
        rw [← hk₀]
        conv_rhs => rw [show k₀ = (k₀ - (j + 1)) + (j + 1) by omega, pow_add, Perm.mul_apply, hx]
      rw [swap_apply_of_ne_of_ne hne_x hne_y]
      exact ⟨j + 1, by omega, rfl⟩
  have hall : ∀ n : ℕ, S (((swap x y * π) ^ n) x) := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.pos_of_ne_zero hk₀0, by simp⟩
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hS _ ih
  rintro ⟨n, hn⟩
  obtain ⟨j, hj, hjy⟩ := hall n
  rw [hn] at hjy
  exact hmin j hj hjy

end Powers

variable {D : Type} [DecidableEq D] {σ : Perm D} {a b c : D}

/-- The interval of successors after a up to and including c. -/
def Sector (σ : Perm D) (a c b : D) : Prop := orb (σ * swap a c) b c

theorem sub_orb (h : orb σ a c) :
    ∀ x y, orb (σ * swap a c) x y → orb σ x y :=
  orb_le (g := σ * swap a c)
    (fun z => (orb σ).trans (orb_apply σ _) (swap_related h z))

theorem either_sector (h : orb σ a c) (hb : orb σ b a) :
    orb (σ * swap a c) b a ∨ Sector σ a c b := by
  have he := join_orb_le_mul_swap σ a c b c
    (le_joinRel (orb σ) a c ((orb σ).trans hb h))
  exact he.elim Or.inr And.left

theorem sector_step (hx : b ≠ a) (hy : b ≠ c) :
    Sector σ a c (σ b) ↔ Sector σ a c b := by
  let r := orb (σ * swap a c)
  have he := orb_apply (σ * swap a c) b
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne hx hy] at he
  exact ⟨r.trans (r.symm he),r.trans he⟩

variable [Finite D]

theorem separated (hn : a ≠ c) (ho : orb σ a c) : ¬ Sector σ a c a := by
  intro he
  let e := swap a c
  have hs : ∀ x, e ((σ * swap a c) x) = (swap a c * σ) (e x) := fun _ => rfl
  have hh := orb_map hs a c he
  dsimp only [e] at hh
  rw [swap_apply_left,swap_apply_right] at hh
  exact not_orb_swap_mul σ hn ((orb_iff_nat _ _ _).mp ((orb σ).symm ho))
    ((orb_iff_nat _ _ _).mp hh)

omit [Finite D] in
theorem sector_left (σ : Perm D) (a c : D) : Sector σ a c (σ a) := by
  have he := orb_apply (σ * swap a c) c
  rw [Perm.mul_apply,swap_apply_right] at he
  exact he

theorem sector_right (hn : a ≠ c) (ho : orb σ a c) : ¬ Sector σ a c (σ c) := by
  have he := orb_apply (σ * swap a c) a
  rw [Perm.mul_apply,swap_apply_left] at he
  exact fun h => separated hn ho ((orb _).trans ((orb _).symm he) h)

theorem sector_potential (hn : a ≠ c) (ho : orb σ a c) :
    ∃ u : D → Bool, ∀ b, u (σ b) = if b = a ∨ b = c then !(u b) else u b := by
  classical
  refine ⟨fun b => decide (Sector σ a c b),?_⟩
  intro b
  by_cases ha : b = a
  · subst b
    simp [sector_left, separated hn ho]
  by_cases hc : b = c
  · subst b
    have hh : Sector σ a c c := (orb _).refl c
    simp [hh,sector_right hn ho]
  simp [ha,hc,sector_step ha hc]

end Planar.Rotation
end

-- Planar.RotationSides
section
/-!
# A side colouring for a cycle

Specify the crossed darts by a symmetric binary indicator. At each
vertex either none or exactly two must be present. The rotation arcs
supply local potentials. The sheet calculation integrates them to a
colour which changes at every crossing and nowhere else.
-/

namespace Planar.Rotation
open Equiv

variable {D : Type} {σ α : Perm D}

theorem orb_const_at {T : Type*} (f : D → T) (σ : Perm D) {a b : D}
    (h : ∀ x, orb σ x a → f (σ x) = f x) (hb : orb σ b a) : f b = f a := by
  classical
  let g (x : D) := if orb σ x a then f x else f a
  have he (x : D) : g (σ x) = g x := by
    have hh : orb σ (σ x) a ↔ orb σ x a :=
      ⟨(orb σ).trans ((orb σ).symm (orb_apply σ x)),(orb σ).trans (orb_apply σ x)⟩
    by_cases hx : orb σ x a
    · simp [g,hh,hx,h x hx]
    simp [g,hh,hx]
  simpa only [g,if_pos hb,if_pos ((orb σ).refl a)] using orb_const he _ _ hb

/-- Two specified positions carry all transitions on this vertex cycle. -/
def PairAt (σ : Perm D) (t : D → Bool) (a c : D) : Prop :=
  a ≠ c ∧ orb σ a c ∧ ∀ x, orb σ x a → (t x = true ↔ x = a ∨ x = c)

def SimpleCurve (σ : Perm D) (t : D → Bool) : Prop :=
  ∀ a, t a = true → ∃ c, PairAt σ t a c

def Sides (σ α : Perm D) (t z : D → Bool) : Prop :=
  (∀ a, z (σ a) = (z a ^^ t a)) ∧ ∀ a, z (α a) = (z a ^^ t a)

variable {t z : D → Bool}

theorem Sides.face (h : Sides σ α t z) (ht : ∀ a, t (α a) = t a)
    (a : D) : z ((σ * α) a) = z a := by
  rw [Perm.mul_apply,h.1,h.2,ht]
  simp

theorem Sides.same (h : Sides σ α t z) {a b : D}
    (ha : ∀ x, orb σ x a → t x = false) (hb : orb σ b a) : z b = z a :=
  orb_const_at z σ (fun x hx => by rw [h.1,ha x hx,Bool.xor_false]) hb

variable [DecidableEq D] [Finite D]

theorem PairAt.potential {a c : D} (h : PairAt σ t a c) :
    ∃ u : D → Bool, (∀ x, u x = true ↔ Sector σ a c x) ∧
      ∀ x, orb σ x a → u (σ x) = (u x ^^ t x) := by
  classical
  refine ⟨fun x => decide (Sector σ a c x),fun _ => decide_eq_true_iff,?_⟩
  intro x hx
  by_cases ha : x = a
  · subst x
    simp [sector_left,separated h.1 h.2.1,(h.2.2 _ hx).mpr (.inl rfl)]
  by_cases hc : x = c
  · subst x
    have hh : Sector σ a c c := (orb _).refl c
    simp [hh,sector_right h.1 h.2.1,(h.2.2 _ hx).mpr (.inr rfl)]
  have he : t x = false := Bool.eq_false_iff.mpr (fun ht =>
    ((h.2.2 _ hx).mp ht).elim ha hc)
  simp [sector_step ha hc,he]

theorem Sides.arc (h : Sides σ α t z) {a c b : D} (hp : PairAt σ t a c)
    (hb : orb σ b a) : Sector σ a c b ↔ z b ≠ z a := by
  obtain ⟨u,hu,hs⟩ := hp.potential
  have h₀ : u a = false := Bool.eq_false_iff.mpr (fun h => separated hp.1 hp.2.1 ((hu a).mp h))
  have hk (x : D) (hx : orb σ x a) : (u (σ x) ^^ z (σ x)) = (u x ^^ z x) := by
    rw [hs x hx,h.1]
    cases u x <;> cases z x <;> cases t x <;> rfl
  have he : (u b ^^ z b) = (u a ^^ z a) := orb_const_at (fun x => u x ^^ z x) σ hk hb
  rw [← hu]
  rw [h₀] at he
  revert he
  cases u b <;> cases z b <;> cases z a <;> decide

theorem SimpleCurve.local_sign (h : SimpleCurve σ t) (b : D) :
    ∃ u : D → Bool, ∀ x, orb σ x b → u (σ x) = (u x ^^ t x) := by
  by_cases hn : ∃ a, orb σ a b ∧ t a = true
  · obtain ⟨a,ha,ht⟩ := hn
    obtain ⟨c,hc⟩ := h a ht
    obtain ⟨u,_,hu⟩ := hc.potential
    exact ⟨u,fun x hx => hu x ((orb σ).trans hx ((orb σ).symm ha))⟩
  refine ⟨fun _ => false,?_⟩
  intro x hx
  have he : t x = false := Bool.eq_false_iff.mpr (fun he => hn ⟨x,hx,he⟩)
  rw [he]
  rfl

theorem SimpleCurve.vertex_sign (h : SimpleCurve σ t) :
    ∃ u : D → Bool, ∀ x, u (σ x) = (u x ^^ t x) := by
  choose v hv using h.local_sign
  let root (x : D) := (Quotient.mk (orb σ) x).out
  refine ⟨fun x => v (root x) x,?_⟩
  intro x
  have hs : root (σ x) = root x := congrArg Quotient.out (Quotient.sound (orb_apply σ x))
  dsimp only
  rw [hs]
  exact hv (root x) x (Quotient.exact (Quotient.out_eq _).symm)

omit [DecidableEq D] [Finite D] in
theorem edge_sign [Fintype D] (hi : Function.Involutive α) (ht : ∀ a, t (α a) = t a)
    (hn : ∀ a, α a = a → t a = false) :
    ∃ v : D → Bool, ∀ a, v (α a) = (v a ^^ t a) := by
  let e := Fintype.equivFin D
  refine ⟨fun a => if e a < e (α a) then t a else false, ?_⟩
  intro a
  dsimp only
  rw [hi a,ht]
  rcases lt_trichotomy (e a) (e (α a)) with h|h|h
  · rw [if_neg h.not_gt, if_pos h, Bool.xor_self]
  · have he := hn a (e.injective h.symm)
    simp [he]
  · rw [if_pos h, if_neg h.not_gt, Bool.false_xor]

omit [Finite D] in
theorem Flat.sides [Fintype D] (hf : Flat σ α) (hi : Function.Involutive α)
    (ht : ∀ a, t (α a) = t a) (hn : ∀ a, α a = a → t a = false)
    (hs : SimpleCurve σ t) :
    ∃ z, Sides σ α t z := by
  obtain ⟨u,hu⟩ := hs.vertex_sign
  obtain ⟨v,hv⟩ := edge_sign hi ht hn
  exact Sheets.integrate (Sheets.twice hf ht u v hu hv)

end Planar.Rotation
end

-- Planar.GraphSides
section
/-!
# Side colours and paths in a graph

A simple path of length at least two together with the edge between
its ends gives a two-sided curve. An internally disjoint second path
avoids that curve and sees the same colour at its two ends.
-/

namespace Planar.Rotation
open Equiv

variable {V : Type} {G : SimpleGraph V} {σ : Perm G.Dart}

/-- The entries at indices zero through n form a simple path. -/
structure PathSeq (G : SimpleGraph V) (x : ℕ → V) (n : ℕ) : Prop where
  step : ∀ i, i < n → G.Adj (x i) (x (i+1))
  inj : ∀ i j, i ≤ n → j ≤ n → x i = x j → i = j

def dart {a b : V} (h : G.Adj a b) : G.Dart := ⟨(a,b),h⟩

namespace PathSeq

variable {x : ℕ → V} {n : ℕ}

def Trace (x : ℕ → V) (n : ℕ) (u v : V) : Prop :=
  (u = x 0 ∧ v = x n) ∨ ∃ i < n, u = x i ∧ v = x (i+1)

def On (x : ℕ → V) (n : ℕ) (u v : V) : Prop :=
  Trace x n u v ∨ Trace x n v u

theorem on_symm (x : ℕ → V) (n : ℕ) (a b : V) : On x n a b ↔ On x n b a :=
  or_comm

theorem on_mem {u v : V} (h : On x n u v) : ∃ i ≤ n, u = x i := by
  rcases h with (⟨h,_⟩ | ⟨i,hi,h,_⟩) | (⟨_,h⟩ | ⟨i,hi,_,h⟩)
  · exact ⟨0,Nat.zero_le _,h⟩
  · exact ⟨i,hi.le,h⟩
  · exact ⟨n,le_rfl,h⟩
  · exact ⟨i+1,hi,h⟩

theorem on_first (h : PathSeq G x n) (hn : 2 ≤ n) (v : V) :
    On x n (x 0) v ↔ v = x n ∨ v = x 1 := by
  constructor
  · rintro ((⟨_,rfl⟩|⟨i,hi,he,rfl⟩)|(⟨_,he⟩|⟨i,hi,_,he⟩))
    · exact .inl rfl
    · have := h.inj _ _ (by omega) hi.le he
      subst i
      exact .inr rfl
    · have := h.inj _ _ (by omega) le_rfl he
      omega
    · have := h.inj _ _ (by omega) hi he
      omega
  · rintro (rfl|rfl)
    · exact .inl (.inl ⟨rfl,rfl⟩)
    · exact .inl (.inr ⟨0,by omega,rfl,rfl⟩)

theorem on_last (h : PathSeq G x n) (hn : 2 ≤ n) (v : V) :
    On x n (x n) v ↔ v = x 0 ∨ v = x (n-1) := by
  constructor
  · rintro ((⟨he,_⟩|⟨i,hi,he,_⟩)|(⟨rfl,_⟩|⟨i,hi,rfl,he⟩))
    · have := h.inj _ _ le_rfl (by omega) he
      omega
    · have := h.inj _ _ le_rfl hi.le he
      omega
    · exact .inl rfl
    · have := h.inj _ _ le_rfl hi he
      exact .inr (congrArg x (by omega))
  · rintro (rfl|rfl)
    · exact .inr (.inl ⟨rfl,rfl⟩)
    · exact .inr (.inr ⟨n-1,by omega,rfl,congrArg x (by omega)⟩)

theorem on_internal (h : PathSeq G x n) {i : ℕ} (hi : 0 < i) (hin : i < n) (v : V) :
    On x n (x i) v ↔ v = x (i-1) ∨ v = x (i+1) := by
  constructor
  · rintro ((⟨he,_⟩|⟨j,hj,he,rfl⟩)|(⟨_,he⟩|⟨j,hj,rfl,he⟩))
    · have := h.inj _ _ hin.le (by omega) he
      omega
    · have := h.inj _ _ hin.le hj.le he
      subst j
      exact .inr rfl
    · have := h.inj _ _ hin.le le_rfl he
      omega
    · have := h.inj _ _ hin.le hj he
      exact .inl (congrArg x (by omega))
  · rintro (rfl|rfl)
    · exact .inr (.inr ⟨i-1,by omega,rfl,congrArg x (by omega)⟩)
    · exact .inl (.inr ⟨i,hin,rfl,rfl⟩)

theorem prev (h : PathSeq G x n) (i : ℕ) (hi : 0 < i) (hin : i ≤ n) :
    G.Adj (x i) (x (i-1)) := by
  have he := (h.step (i-1) (by omega)).symm
  rwa [Nat.sub_add_cancel hi] at he

theorem two (h : PathSeq G x n) (hn : 2 ≤ n) (e : G.Adj (x 0) (x n))
    {i : ℕ} (hi : i ≤ n) :
    ∃ a b, G.Adj (x i) a ∧ G.Adj (x i) b ∧ a ≠ b ∧
      ∀ v, On x n (x i) v ↔ v = a ∨ v = b := by
  by_cases h₀ : i = 0
  · subst i
    exact ⟨_,_,e,h.step 0 (by omega),
      fun he => by have := h.inj _ _ le_rfl (by omega) he; omega,h.on_first hn⟩
  by_cases he : i = n
  · subst i
    exact ⟨_,_,e.symm,h.prev n (by omega) le_rfl,
      fun he => by have := h.inj _ _ (by omega) (by omega) he; omega,h.on_last hn⟩
  exact ⟨_,_,h.prev i (by omega) hi,h.step i (by omega),
    fun he => by have := h.inj _ _ (by omega) (by omega) he; omega,
    h.on_internal (by omega) (by omega)⟩

/-- The mask on darts has no orientation dependence. -/
noncomputable def toggle (x : ℕ → V) (n : ℕ) (d : G.Dart) : Bool := by
  classical
  exact decide (On x n d.toProd.1 d.toProd.2)

theorem toggle_on (d : G.Dart) :
    toggle x n d = true ↔ On x n d.toProd.1 d.toProd.2 := by
  classical
  exact decide_eq_true_iff

theorem toggle_rev (a : G.Dart) :
    toggle x n (reverse G a) = toggle x n a := by
  apply Bool.eq_iff_iff.mpr
  rw [toggle_on,toggle_on]
  exact on_symm _ _ _ _

variable [Fintype G.Dart]

theorem pair_at (hp : Plane σ) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hn : b ≠ c) (h : ∀ v, On x n a v ↔ v = b ∨ v = c) :
    PairAt σ (toggle x n) (dart hab) (dart hac) := by
  refine ⟨fun he => hn (congrArg (fun z : G.Dart => z.toProd.2) he),
    (hp.order _ _).mpr rfl,?_⟩
  intro d hd
  have he : d.toProd.1 = a := (hp.order _ _).mp hd
  rw [toggle_on,he,h]
  constructor
  · rintro (hb|hc)
    · exact .inl (SimpleGraph.Dart.ext _ _ (Prod.ext he hb))
    · exact .inr (SimpleGraph.Dart.ext _ _ (Prod.ext he hc))
  · rintro (rfl|rfl)
    · exact .inl rfl
    · exact .inr rfl

theorem curve (h : PathSeq G x n) (hn : 2 ≤ n) (e : G.Adj (x 0) (x n))
    (hp : Plane σ) : SimpleCurve σ (toggle x n) := by
  intro d hd
  have he := (toggle_on _).mp hd
  obtain ⟨i,hi,hu⟩ := on_mem he
  obtain ⟨a,b,ha,hb,hne,hsp⟩ := h.two hn e hi
  rw [hu,hsp] at he
  rcases he with he | he
  · have eq : d = dart ha := SimpleGraph.Dart.ext _ _ (Prod.ext hu he)
    rw [eq]
    exact ⟨_,pair_at hp ha hb hne hsp⟩
  · have eq : d = dart hb := SimpleGraph.Dart.ext _ _ (Prod.ext hu he)
    rw [eq]
    exact ⟨_,pair_at hp hb ha hne.symm (fun v => (hsp v).trans or_comm)⟩

theorem sides (h : PathSeq G x n) (hn : 2 ≤ n) (e : G.Adj (x 0) (x n))
    (hp : Plane σ) : ∃ z, Sides σ (reverse G) (toggle x n) z := by
  classical
  exact hp.flat.sides SimpleGraph.Dart.symm_symm toggle_rev
    (fun a ha => (reverse_ne a ha).elim) (h.curve hn e hp)

variable {z : G.Dart → Bool}

theorem away (hp : Plane σ) (hz : Sides σ (reverse G) (toggle x n) z)
    (a : G.Dart) (ha : ∀ j ≤ n, a.toProd.1 ≠ x j) :
    (∀ d : G.Dart, d.toProd.1 = a.toProd.1 → z d = z a) ∧ z (reverse G a) = z a := by
  have hf (d : G.Dart) (hd : orb σ d a) : toggle x n d = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨i,hi,he⟩ := on_mem ((toggle_on _).mp ht)
    exact ha i hi (((hp.order _ _).mp hd).symm.trans he)
  refine ⟨fun _ h => hz.same hf ((hp.order _ _).mpr h),?_⟩
  rw [hz.2, hf _ ((orb σ).refl a), Bool.xor_false]

theorem along {y : ℕ → V} {m : ℕ} (p : PathSeq G y m) (hm : 2 ≤ m)
    (hp : Plane σ) (hz : Sides σ (reverse G) (toggle x n) z)
    (ha : ∀ i, 0 < i → i < m → ∀ j ≤ n, y i ≠ x j) :
    z (dart (p.step 0 (by omega))) = z (dart (p.prev m (by omega) le_rfl)) := by
  let d := dart (p.step 0 (by omega))
  have he (i : ℕ) (hi : 0 < i) (him : i < m) (a : G.Dart) (hx : a.toProd.1 = y i) :
      z d = z a := by
    induction i generalizing a with
    | zero => omega
    | succ i ih =>
      let b := dart (p.step i (by omega))
      have ht := away hp hz (reverse G b) (ha _ hi him)
      have hr : z b = z (reverse G b) := ht.2
      have hh : z d = z b := by
        by_cases h : i = 0
        · subst i
          rfl
        exact ih (by omega) (by omega) b rfl
      exact hh.trans (hr.trans (ht.1 a hx).symm)
  let a := dart (p.prev m (by omega) le_rfl)
  have ht := away hp hz (reverse G a) (ha (m-1) (by omega) (by omega))
  exact (he (m-1) (by omega) (by omega) (reverse G a) rfl).trans ht.2.symm

end PathSeq
end Planar.Rotation
end

-- Planar.Theta
section
/-!
# Comparing neighbours across an edge

Two internally disjoint paths supplement the edge between their ends.
At either end, read the first edges of the two paths starting from
the common edge. A planar rotation gives opposite answers.
-/

namespace Planar.Rotation
open Equiv

variable {V : Type} {G : SimpleGraph V} {σ : Perm G.Dart}
    [Fintype G.Dart] [DecidableEq G.Dart]

/-- At v, read p before q starting immediately after a. -/
def Before (σ : Perm G.Dart) {v a p q : V}
    (ea : G.Adj v a) (ep : G.Adj v p) (eq : G.Adj v q) : Prop :=
  Sector σ (dart ea) (dart eq) (dart ep)

theorem Plane.theta (hp : Plane σ)
    {x y : ℕ → V} {n m : ℕ} (h : PathSeq G x n) (p : PathSeq G y m)
    (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : G.Adj (x 0) (x n)) (h₀ : y 0 = x 0) (h₁ : y m = x n)
    (ha : ∀ i, 0 < i → i < m → ∀ j ≤ n, y i ≠ x j) :
    Sector σ (dart e) (dart (h.step 0 (by omega))) (dart (p.step 0 (by omega))) ↔
    ¬Sector σ (dart e.symm) (dart (h.prev n (by omega) le_rfl))
      (dart (p.prev m (by omega) le_rfl)) := by
  obtain ⟨z,hz⟩ := h.sides hn e hp
  have hn₀ : x n ≠ x 1 := fun he => by
    have := h.inj _ _ le_rfl (by omega) he
    omega
  have hn₁ : x 0 ≠ x (n-1) := fun he => by
    have := h.inj _ _ (by omega) (by omega) he
    omega
  have he := hz.2 (dart e)
  have ht : PathSeq.toggle x n (dart e) = true :=
    (PathSeq.toggle_on _).mpr (.inl (.inl ⟨rfl,rfl⟩))
  rw [ht] at he
  change z (dart e.symm) = _ at he
  rw [hz.arc (PathSeq.pair_at hp e (h.step 0 (by omega)) hn₀ (h.on_first hn))
        ((hp.order _ _).mpr h₀),
      hz.arc (PathSeq.pair_at hp e.symm (h.prev n (by omega) le_rfl) hn₁ (h.on_last hn))
        ((hp.order _ _).mpr h₁), PathSeq.along p hm hp hz ha, he]
  cases z (dart (p.prev m (by omega) le_rfl)) <;> cases z (dart e) <;> decide

end Planar.Rotation
end

-- Planar.SectorOrder
section
/-!
# Reading a cyclic order from a marked position
-/

namespace Planar.Rotation
open Equiv

variable {D : Type} [DecidableEq D] [Finite D] {σ : Perm D} {a b c : D}

theorem sector_flip (hne : a ≠ c) (h : orb σ a c) (hb : orb σ b a) :
    Sector σ a c b ↔ ¬ Sector σ c a b := by
  unfold Sector
  rw [swap_comm c a]
  constructor
  · intro hm hn
    exact separated hne h ((orb _).trans ((orb _).symm hn) hm)
  · intro hn
    exact (either_sector h hb).resolve_left hn

theorem sector_iff_rank (hne : a ≠ c) (hb : b ≠ a)
    (hc : ∃ k : ℕ, (σ ^ k) a = c) :
    Sector σ a c b ↔ ∃ j ≤ Nat.find hc, (σ ^ j) a = b := by
  let k := Nat.find hc
  have hk : (σ ^ k) a = c := Nat.find_spec hc
  have hk₀ : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega,pow_zero,Perm.one_apply] at hk
    exact hne hk
  have ha (j : ℕ) (hj : 0 < j) (hj' : j ≤ k) : (σ ^ j) a ≠ a := by
    intro he
    apply Nat.find_min hc (show k - j < k by omega)
    rw [← hk]
    conv_rhs => rw [show k = k-j+j by omega, pow_add, Perm.mul_apply,he]
  constructor
  · intro h
    have hh := (orb_iff_nat _ _ _).mp h
    obtain ⟨i,rfl⟩ := hh
    clear h hb
    suffices h : ∃ j, 0 < j ∧ j ≤ k ∧ (σ ^ j) a = ((σ * swap a c) ^ i) c by
      exact ⟨h.choose,h.choose_spec.2⟩
    induction i with
    | zero => exact ⟨k,hk₀,le_rfl,hk⟩
    | succ i ih =>
      rw [pow_succ',Perm.mul_apply,Perm.mul_apply]
      obtain ⟨j,hpos,hj,hj'⟩ := ih
      rw [← hj']
      by_cases he : (σ ^ j) a = c
      · rw [he,swap_apply_right]
        exact ⟨1,by omega,hk₀,by simp⟩
      rw [swap_apply_of_ne_of_ne (ha j hpos hj) he]
      have hlt : j < k := lt_of_le_of_ne hj (fun e => he (e.symm ▸ hk))
      exact ⟨j+1,by omega,hlt,by rw [pow_succ',Perm.mul_apply]⟩
  · rintro ⟨j,hj,rfl⟩
    induction j with
    | zero => exact (hb (by simp)).elim
    | succ j ih =>
      rw [pow_succ',Perm.mul_apply]
      by_cases hj₀ : j = 0
      · subst j
        simpa using sector_left σ a c
      exact (sector_step (ha j (by omega) (by omega)) (Nat.find_min hc hj)).mpr
        (ih (by omega) (ha j (by omega) (by omega)))

theorem sector_exchange (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : orb σ b a) (hc : orb σ c a) :
    Sector σ a c b ↔ ¬ Sector σ a b c := by
  have hb' := (orb_iff_nat _ _ _).mp hb
  have hc' := (orb_iff_nat _ _ _).mp hc
  rw [sector_iff_rank hac hab.symm hc', sector_iff_rank hab hac.symm hb']
  constructor
  · rintro ⟨i,hi,he⟩ ⟨j,hj,hf⟩
    have := Nat.find_min' hb' he
    have := Nat.find_min' hc' hf
    exact hbc (he.symm.trans ((congrArg (fun t : ℕ => (σ ^ t) a) (show i = j by omega)).trans hf))
  · intro hn
    have h : Nat.find hb' ≤ Nat.find hc' := by
      by_contra! h
      exact hn ⟨_,h.le,Nat.find_spec hc'⟩
    exact ⟨_,h,Nat.find_spec hb'⟩

end Planar.Rotation
end

-- Planar.RotationBack
section
/-!
# Reversing all orders simultaneously
-/

namespace Planar.Rotation
open Equiv

variable {D : Type} {σ α : Perm D}

theorem orb_back (π : Perm D) (a b : D) : orb π⁻¹ a b → orb π a b := by
  apply orb_le
  intro z
  have he := orb_apply π (π⁻¹ z)
  rw [perm_apply_inv_self] at he
  exact (orb π).symm he

theorem orb_inverse (π : Perm D) : orb π⁻¹ = orb π := by
  apply Setoid.ext
  intro a b
  exact ⟨orb_back π a b,by simpa using orb_back π⁻¹ a b⟩

theorem cyc_inverse (π : Perm D) : cyc π⁻¹ = cyc π := by
  unfold cyc
  rw [orb_inverse]

theorem comps_back [Finite D] (σ α : Perm D) : comps σ α ≤ comps σ⁻¹ α := by
  refine card_quot_le_of_le (closure_orbit_le ?_)
  rintro g (rfl|rfl) z
  · exact orb_in_conn _ _ _ _ (orb_back _ _ _ (orb_apply σ⁻¹ z))
  · exact edge_in_conn _ _ _

theorem Flat.back [Fintype D] (h : Flat σ α) (hi : Function.Involutive α) : Flat σ⁻¹ α := by
  have he : α⁻¹ = α := Perm.ext fun x => α.injective (by rw [perm_apply_inv_self,hi x])
  have hc : comps σ⁻¹ α = comps σ α :=
    le_antisymm (by simpa using comps_back σ⁻¹ α) (comps_back σ α)
  have hh : cyc (σ⁻¹ * α) = cyc (σ * α) := by
    have hh := cyc_inverse (σ * α)
    rw [mul_inv_rev, he] at hh
    have ht := numOrbits_conj (α * σ⁻¹) σ⁻¹
    rw [← mul_assoc, mul_assoc (σ⁻¹ * α), mul_inv_cancel, mul_one] at ht
    exact ht.trans hh
  unfold Flat at *
  rw [cyc_inverse,hh,hc,h]

theorem Plane.back {V : Type} {G : SimpleGraph V} [Fintype G.Dart] {σ : Perm G.Dart}
    (h : Plane σ) : Plane σ⁻¹ :=
  ⟨h.flat.back SimpleGraph.Dart.symm_symm,fun a b => by rw [orb_inverse,h.order]⟩

variable [DecidableEq D] {a b c : D}

theorem sector_back (hb : b ≠ a) (hc : b ≠ c) :
    Sector σ⁻¹ a c b ↔ Sector σ c a b := by
  let e := swap a c
  have he : ∀ x, e (e x) = x := swap_apply_self _ _
  unfold Sector
  rw [swap_comm c a,← orb_inverse (σ⁻¹ * swap a c),mul_inv_rev,inv_inv,swap_inv]
  change orb (e * σ) b c ↔ orb (σ * e) b a
  have h₀ : e b = b := swap_apply_of_ne_of_ne hb hc
  have h₁ : e c = a := swap_apply_right a c
  have h₂ : e a = c := swap_apply_left a c
  constructor
  · intro hm
    have hh (x : D) : e ((e * σ) x) = (σ * e) (e x) := by
      rw [Perm.mul_apply,Perm.mul_apply,he,he]
    simpa only [h₀,h₁] using orb_map hh _ _ hm
  · intro hm
    have hh (x : D) : e ((σ * e) x) = (e * σ) (e x) := rfl
    simpa only [h₀,h₂] using orb_map hh _ _ hm

end Planar.Rotation
end

-- Planar.SweepRotationCount
section
/-!
# Counting orbits using labels

A label constant along a permutation identifies its orbits if every
fiber lies in one orbit. The same argument applies to two generators.
-/

namespace Planar.Sweep

open Equiv Rotation

variable {D T : Type}

theorem count_labels {r : Setoid D} (f : D → T)
    (hs : Function.Surjective f) (he : ∀ a b, r a b ↔ f a = f b) :
    Nat.card (Quotient r) = Nat.card T := by
  let g : Quotient r → T := Quotient.lift f (fun a b => (he a b).mp)
  have hi : Function.Injective g := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        exact fun h => Quotient.sound ((he a b).mpr h)
  have ho : Function.Surjective g := by
    intro z
    obtain ⟨a,rfl⟩ := hs z
    exact ⟨Quotient.mk _ a,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective g ⟨hi,ho⟩)

theorem cyc_labels {ρ : Perm D} (f : D → T) (hs : Function.Surjective f)
    (hc : ∀ a, f (ρ a) = f a) (hb : ∀ a b, f a = f b → orb ρ a b) :
    cyc ρ = Nat.card T :=
  count_labels f hs (fun a b => ⟨orb_const hc a b,hb a b⟩)

theorem conn_const {ρ τ : Perm D} {f : D → T}
    (hv : ∀ a, f (ρ a) = f a) (he : ∀ a, f (τ a) = f a) :
    ∀ a b, conn ρ τ a b → f a = f b := by
  refine closure_orbit_le (t := Setoid.ker f) ?_
  rintro g (rfl|rfl) z
  · exact hv z
  · exact he z

theorem conn_labels {ρ τ : Perm D} (f : D → T) (hs : Function.Surjective f)
    (hv : ∀ a, f (ρ a) = f a) (he : ∀ a, f (τ a) = f a)
    (hb : ∀ a b, f a = f b → conn ρ τ a b) :
    comps ρ τ = Nat.card T :=
  count_labels f hs (fun a b => ⟨conn_const hv he a b,hb a b⟩)

theorem orb_unchanged {ρ : Perm D} (f : D → T) (hc : ∀ a, f (ρ a) = f a) (a : D) :
    f (ρ⁻¹ a) = f a := by
  simpa only [perm_apply_inv_self] using (hc (ρ⁻¹ a)).symm

end Planar.Sweep
end

-- Planar.TreeOrbit
section
/-!
# Computable orbit labels

A label is the set reached by a bounded expansion along a permutation
and its inverse. The label type contains only sets reached from some
element, and hence has cardinality at most the size of the original set.
-/

namespace Planar.Tree.Radial

open Rotation Equiv

namespace Cycles

variable {D : Type} [Fintype D] [DecidableEq D]

def arcs (σ : Perm D) : Arcs D D := ⟨σ, id⟩

def group (σ : Perm D) (x : D) : Finset D :=
  (arcs σ).ball x (Fintype.card D)

lemma mem_group (σ : Perm D) (x y : D) : y ∈ group σ x ↔ orb σ y x := by
  constructor
  · intro hy
    unfold group at hy
    generalize Fintype.card D = k at hy
    induction k generalizing y with
    | zero =>
      have he : y = x := by simpa [Arcs.ball] using hy
      subst y
      exact (orb _).refl _
    | succ k ih =>
      rcases Arcs.mem_up.mp hy with rfl | ⟨⟨d,_|_⟩,hd,rfl⟩
      · exact (orb _).refl _
      · exact (orb σ).trans ((orb σ).symm (orb_apply σ d)) (ih _ hd)
      · exact (orb σ).trans (orb_apply σ d) (ih _ hd)
  · intro ho
    have he : (arcs σ).up x (group σ x) = group σ x :=
      ((arcs σ).ball_stable_or_large x (Fintype.card D)).resolve_right
        (not_lt.mpr (Finset.card_le_univ _))
    have ht (d : D × Bool) (hd : (arcs σ).tgt d ∈ group σ x) :
        (arcs σ).src d ∈ group σ x := he ▸ Arcs.mem_up.mpr (.inr ⟨d,hd,rfl⟩)
    have hh (d : D) : (σ d ∈ group σ x) = (d ∈ group σ x) :=
      propext ⟨ht (d,false), ht (d,true)⟩
    exact (orb_const (f := fun z => z ∈ group σ x) hh y x ho).mpr ((arcs σ).mem_ball x _)

abbrev Label (σ : Perm D) := ↥(Finset.univ.image (group σ))

def label (σ : Perm D) (x : D) : Label σ :=
  ⟨group σ x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩

lemma onto (σ : Perm D) : Function.Surjective (label σ) := by
  rintro ⟨U,hu⟩
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
  exact ⟨x,rfl⟩

lemma label_iff (σ : Perm D) (x y : D) : label σ x = label σ y ↔ orb σ x y := by
  rw [Subtype.ext_iff]
  change group σ x = group σ y ↔ _
  constructor
  · intro he
    rw [← mem_group, ← he]
    exact (arcs σ).mem_ball x _
  · intro h
    ext d
    rw [mem_group, mem_group]
    exact ⟨fun hd => (orb σ).trans hd h, fun hd => (orb σ).trans hd ((orb σ).symm h)⟩

lemma step (σ : Perm D) (x : D) : label σ (σ x) = label σ x :=
  (label_iff _ _ _).mpr (orb_apply _ _)

lemma count (σ : Perm D) : Fintype.card (Label σ) = cyc σ := by
  rw [← Nat.card_eq_fintype_card]
  exact (Sweep.count_labels _ (onto σ) (fun x y => (label_iff σ x y).symm)).symm

lemma bound (σ : Perm D) : Fintype.card (Label σ) ≤ Fintype.card D :=
  Fintype.card_le_of_surjective _ (onto σ)

end Cycles
end Planar.Tree.Radial
end

-- Planar.TreeRadialPlane
section
/-!
# The dual radial graph of a plane rotation

A dart gives one oriented medial edge between successive sites of a
vertex star, and one oriented radial edge from that vertex to its
incident face. The two pairings cancel separately along the vertex
cycles and along the face cycles.
-/

namespace Planar.Tree.Radial

open Equiv Rotation OMA.S_b2_tcs_0771 Sweep.Medial

variable {n : ℕ} {G : SimpleGraph (Fin n)} {σ : Perm G.Dart}

def ordinary (σ : Perm G.Dart) : Arcs G.Dart (Edge G) :=
  ⟨site, fun d => site (σ d)⟩

lemma same_site (d e : G.Dart) : site d = site e ↔ orb (reverse G) d e := by
  constructor
  · intro h
    have hh (a : G.Dart) : orb (reverse G) a (dart (site a)) := by
      rcases dart_of_site a with ha | ha
      · exact Eq.mpr (congrArg (fun z => orb (reverse G) z (dart (site a))) ha) ((orb _).refl _)
      · exact Eq.mpr (congrArg (fun z => orb (reverse G) z (dart (site a))) ha)
          (orb_apply (reverse G) (dart (site a)))
    exact (orb _).trans ((h ▸ hh d : orb (reverse G) d (dart (site e))))
      ((orb _).symm (hh e))
  · exact orb_const (f := site) (fun d => site_symm d) d e

lemma edge_count [DecidableRel G.Adj] : cyc (reverse G) = Fintype.card (Edge G) := by
  rw [← Nat.card_eq_fintype_card]
  exact Sweep.count_labels site (fun e => ⟨dart e, site_dart e⟩) (fun d e => (same_site d e).symm)

variable [Fintype G.Dart]

abbrev Vertex (σ : Perm G.Dart) := Fin n ⊕ Cycles.Label (faceStep σ)

def radial (σ : Perm G.Dart) : Arcs G.Dart (Vertex σ) :=
  ⟨fun d => .inl d.toProd.1, fun d => .inr (Cycles.label (faceStep σ) d.symm)⟩

lemma face_next (σ : Perm G.Dart) (d : G.Dart) :
    Cycles.label (faceStep σ) (σ d) = Cycles.label (faceStep σ) d.symm := by
  have hh := Cycles.step (faceStep σ) d.symm
  simpa only [faceStep, Perm.mul_apply, show ∀ a, reverse G a = a.symm from fun _ => rfl, SimpleGraph.Dart.symm_symm] using hh

lemma same_vertex (h : Plane σ) (d : G.Dart) : (σ d).toProd.1 = d.toProd.1 :=
  (h.order ..).mp (orb_apply σ d)

lemma vertex_count (h : Plane σ) (hn : ∀ x, ∃ y, G.Adj x y) :
    cyc σ = Fintype.card (Fin n) := by
  rw [← Nat.card_eq_fintype_card]
  refine Sweep.count_labels (fun d : G.Dart => d.toProd.1) ?_ h.order
  intro x
  obtain ⟨y,hy⟩ := hn x
  exact ⟨⟨(x,y),hy⟩,rfl⟩

lemma propagate {T : Type*} (h : Plane σ) (hc : G.Preconnected) (f : G.Dart → T)
    (hs : ∀ d, f (σ d) = f d) (ht : ∀ d, f d.symm = f d) :
    ∀ a b, f a = f b := by
  intro a b
  let p (x : Fin n) := ∃ d : G.Dart, d.toProd.1 = x ∧ f d = f a
  have hv (d : G.Dart) : p d.toProd.1 ↔ f d = f a := by
    constructor
    · rintro ⟨e,he,hf⟩
      exact (orb_const hs d e ((h.order ..).mpr he.symm)).trans hf
    · exact fun hd => ⟨d,rfl,hd⟩
  have hj (x y : Fin n) (he : G.Adj x y) : p x ↔ p y := by
    let d : G.Dart := ⟨(x,y),he⟩
    exact (hv d).trans (by rw [← ht d]; exact (hv d.symm).symm)
  exact ((hv b).mp ((Demand.reach_iff p hj (hc a.toProd.1 b.toProd.1)).mp
    ((hv a).mpr rfl))).symm

lemma component_count (h : Plane σ) (hc : G.Preconnected) [Nonempty G.Dart] :
    comps σ (reverse G) = 1 := by
  let f := Quotient.mk (conn σ (reverse G))
  have hs (d : G.Dart) : f (σ d) = f d := Quotient.sound (vert_in_conn _ _ d)
  have ht (d : G.Dart) : f d.symm = f d := Quotient.sound (edge_in_conn _ _ d)
  have hh : comps σ (reverse G) = Nat.card Unit := by
    obtain ⟨d⟩ := ‹Nonempty G.Dart›
    exact Sweep.conn_labels (fun _ => ()) (fun _ => ⟨d,rfl⟩) (fun _ => rfl) (fun _ => rfl)
      (fun a b _ => Quotient.exact (propagate h hc f hs ht a b))
  simpa using hh

lemma ordinary_connected (h : Plane σ) (hc : G.Preconnected) :
    (ordinary σ).Connected := by
  intro p hp a b
  have he := propagate h hc (fun d => p (site d)) (fun d => (hp d).symm)
    (fun d => by rw [site_symm]) (dart a) (dart b)
  simpa only [site_dart] using he

lemma radial_connected (h : Plane σ) (hc : G.Preconnected) (hn : ∀ x, ∃ y, G.Adj x y) :
    (radial σ).Connected := by
  intro p hp a b
  have hh (d : G.Dart) :
      p (.inl d.toProd.1) = p (.inr (Cycles.label (faceStep σ) d)) := by
    obtain ⟨e,rfl⟩ := σ.surjective d
    rw [same_vertex h, face_next]
    exact hp e
  have hp' := propagate h hc (fun d => p (.inl d.toProd.1))
    (fun d => congrArg (fun x => p (.inl x)) (same_vertex h d))
    (fun d => (hh d.symm).trans (hp d).symm)
  have hr (z : Vertex σ) : ∃ d : G.Dart, p z = p (.inl d.toProd.1) := by
    rcases z with x | y
    · obtain ⟨v,hv⟩ := hn x
      exact ⟨⟨(x,v),hv⟩,rfl⟩
    · obtain ⟨d,rfl⟩ := Cycles.onto _ y
      exact ⟨d,(hh d).symm⟩
  obtain ⟨d,hd⟩ := hr a
  obtain ⟨e,he⟩ := hr b
  exact hd.trans ((hp' d e).trans he.symm)

lemma orthogonal (h : Plane σ) (p : Edge G → ℤ) (q : Vertex σ → ℤ) :
    Arcs.pair ((ordinary σ).gradient p) ((radial σ).gradient q) = 0 := by
  let f (d : G.Dart) := q (.inl d.toProd.1)
  let g (d : G.Dart) := q (.inr (Cycles.label (faceStep σ) d.symm))
  have hs : ∑ d, p (site (σ d)) * f d = ∑ d, p (site d) * f d := by
    refine Fintype.sum_equiv σ _ _ fun d => ?_
    simp only [f, same_vertex h]
  have ht : ∑ d, p (site (σ d)) * g d = ∑ d, p (site d) * g d := by
    refine Fintype.sum_equiv (reverse G * σ) _ _ fun d => ?_
    change _ = p (site (σ d).symm) * g (σ d).symm
    simp only [g, site_symm, SimpleGraph.Dart.symm_symm, face_next]
  change ∑ d, (p (site d) - p (site (σ d))) * (f d - g d) = 0
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, hs, ht, sub_self]

variable [DecidableRel G.Adj]

lemma euler (h : Plane σ) (hc : G.Preconnected) (hn : ∀ x, ∃ y, G.Adj x y)
    [Nonempty G.Dart] :
    Fintype.card (Edge G) + Fintype.card (Vertex σ) = Fintype.card G.Dart + 2 := by
  have hh := h.flat
  rw [Flat, component_count h hc, vertex_count h hn, edge_count] at hh
  rw [Fintype.card_sum, Cycles.count, faceStep]
  omega

lemma dual (h : Plane σ) (hc : G.Preconnected) (hn : ∀ x, ∃ y, G.Adj x y)
    [Nonempty G.Dart] : (ordinary σ).Dual (radial σ) :=
  ⟨ordinary_connected h hc, radial_connected h hc hn, orthogonal h, euler h hc hn⟩

omit [DecidableRel G.Adj] in
lemma order (h : Plane σ) (U : Finset (Edge G)) :
    Arcs.size ((ordinary σ).cut U) = 2 * (rims h).order U := by
  have he (d : G.Dart) :
      ((((ordinary σ).cut U d).natAbs : ℕ) : ℤ) =
        Demand.edgeFee U U ((rims h).edge d) := by
    change _ = Demand.edgeFee U U (site d, site (σ d))
    by_cases hx : site d ∈ U <;> by_cases hy : site (σ d) ∈ U <;>
      simp [Arcs.cut, Arcs.gradient, ordinary, Arcs.bit, Demand.edgeFee,
        Demand.split_pair, Demand.bit, hx, hy]
  have ht := (rims h).twice_order U
  rw [(rims h).cut_sum] at ht
  have hh : (Arcs.size ((ordinary σ).cut U) : ℤ) = 2 * ((rims h).order U : ℤ) := by
    simpa only [Arcs.size, Nat.cast_sum, he] using ht
  omega

theorem plane_balance_iff (h : Plane σ) (hc : G.Preconnected) (hn : ∀ x, ∃ y, G.Adj x y)
    (R : (Incidence.ofEdges G hn).Representatives)
    {L : List G.Dart} (he : ∀ e, e ∈ L) (x : Edge G) (K : ℕ)
    (W : Finset (Fin n)) (hw : 0 < W.card) :
    balance (ordinary σ) (radial σ) L x R K W = true ↔
      R.Balanced (Medial.ofPlane h hn).order (K / 2) W := by
  let _ : Nonempty G.Dart := ⟨dart x⟩
  let _ : Nonempty (Vertex σ) := ⟨.inl x.val.1⟩
  exact balance_iff (dual h hc hn) he (order h) x hw

end Planar.Tree.Radial
end

-- Planar.TreeRadialLocal
section
/-!
# Connectivity of site incidences at a radial vertex

At a vertex of the input graph use its star rotation. At a face use the
face permutation. In either case agreement on each edge incident to
the radial vertex propagates all the way around it, with repetitions
allowed in the sequence of sites.
-/

namespace Planar.Tree.Radial

open Equiv Rotation OMA.S_b2_tcs_0771 Sweep.Medial

namespace Arcs

variable {E X Y : Type*} [DecidableEq Y]

def Incident (B : Arcs E Y) (y : Y) (e : E) : Prop := y ∈ ({B.tail e,B.head e} : Finset Y)

def Local (A : Arcs E X) (B : Arcs E Y) : Prop :=
  ∀ y (U : Finset X),
    (∃ e, B.Incident y e ∧ (A.tail e ∈ U ∨ A.head e ∈ U)) →
    (∃ e, B.Incident y e ∧ (A.tail e ∉ U ∨ A.head e ∉ U)) →
      ∃ e, B.Incident y e ∧ ¬(A.tail e ∈ U ↔ A.head e ∈ U)

lemma local_of_agreement {A : Arcs E X} {B : Arcs E Y}
    (h : ∀ y (U : Finset X), (∀ e, B.Incident y e → (A.tail e ∈ U ↔ A.head e ∈ U)) →
      ∀ a b, B.Incident y a → B.Incident y b → (A.tail a ∈ U ↔ A.tail b ∈ U)) :
    A.Local B := by
  rintro y U ⟨a,ha,hu⟩ ⟨b,hb,hv⟩
  by_contra hn
  have he (e) (hi : B.Incident y e) : A.tail e ∈ U ↔ A.head e ∈ U :=
    by_contra (fun he => hn ⟨e,hi,he⟩)
  have hh := (h y U he a b ha hb).mp (hu.elim id (he a ha).mpr)
  exact hv.elim (fun h => h hh) (fun h => h ((he b hb).mp hh))

end Arcs

variable {n : ℕ} {G : SimpleGraph (Fin n)} [Fintype G.Dart] {σ : Perm G.Dart}

lemma incident_vertex (σ : Perm G.Dart) (d : G.Dart) (x : Fin n) :
    (radial σ).Incident (.inl x) d ↔ x = d.toProd.1 := by
  simp [Arcs.Incident, radial]

lemma incident_face (σ : Perm G.Dart) (d : G.Dart) (x : Cycles.Label (faceStep σ)) :
    (radial σ).Incident (.inr x) d ↔ x = Cycles.label (faceStep σ) d.symm := by
  simp [Arcs.Incident, radial]

theorem local_radial (h : Plane σ) : (ordinary σ).Local (radial σ) := by
  apply Arcs.local_of_agreement
  intro y U he a b ha hb
  change site a ∈ U ↔ site b ∈ U
  rcases y with x | x
  · rw [incident_vertex] at ha hb
    have hab := (h.order a b).mpr (ha.symm.trans hb)
    apply Iff.of_eq
    refine orb_const_at (fun d => site d ∈ U) σ ?_ hab
    intro d hd
    have hi := (incident_vertex σ d x).mpr (hb.trans ((h.order ..).mp hd).symm)
    exact propext (he d hi).symm
  · rw [incident_face] at ha hb
    have hab := (Cycles.label_iff ..).mp (ha.symm.trans hb)
    rw [← site_symm a, ← site_symm b]
    apply Iff.of_eq
    refine orb_const_at (fun d => site d ∈ U) (faceStep σ) ?_ hab
    intro d hd
    have hi : (radial σ).Incident (.inr x) d.symm := by
      rw [incident_face, SimpleGraph.Dart.symm_symm]
      exact hb.trans ((Cycles.label_iff ..).mpr hd).symm
    change (site (σ d.symm) ∈ U) = (site d ∈ U)
    rw [← site_symm d]
    exact propext (he d.symm hi).symm

end Planar.Tree.Radial
end

-- Planar.RadialColor
section
/-!
# Color propagation around radial vertices

Suppose an exterior set V is separated from Q by precisely the
portion of the boundary of Q assigned to band j. Use V off the band
and its union with Q on the band. At each radial vertex this choice
has no color changes.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] [DecidableEq Y]
    {j : ℕ} {a b : Y} {k : Y → ℕ} {Q : Finset X}
omit [Fintype E] in
lemma incident_iff : B.Incident a e ↔ a = B.tail e ∨ a = B.head e := by
  simp [Incident]

omit [Fintype E] in
lemma Incident.tail (B : Arcs E Y) (e : E) : B.Incident (B.tail e) e :=
  incident_iff.mpr (.inl rfl)

omit [Fintype E] in
lemma Incident.head (B : Arcs E Y) (e : E) : B.Incident (B.head e) e :=
  incident_iff.mpr (.inr rfl)

def sees (A : Arcs E X) (B : Arcs E Y) (U : Finset X) (a : Y) :=
  ∃ e, B.Incident a e ∧ (A.tail e ∈ U ∨ A.head e ∈ U)

lemma Local.uniform (h : A.Local B)
    (hu : ∀ f, B.Incident a f → f ∉ A.border U) (ha : B.Incident a e) :
    A.sees B U a ↔ A.tail e ∈ U := by
  refine ⟨fun hs => ?_,fun hx => ⟨e,ha,.inl hx⟩⟩
  by_contra ht
  obtain ⟨f,hf,hb⟩ := h a U hs ⟨e,ha,.inl ht⟩
  exact hu f hf (mem_border.mpr hb)

def OneBand (A : Arcs E X) (B : Arcs E Y) (k : Y → ℕ) (Q : Finset X) :=
  ∀ e ∈ A.border Q, k (B.tail e) = k (B.head e)

def Portion (A : Arcs E X) (B : Arcs E Y) (k : Y → ℕ) (j : ℕ)
    (Q V : Finset X) :=
  Disjoint Q V ∧ ∀ e, e ∈ A.border V ↔ e ∈ A.border Q ∧ k (B.tail e) = j

def color (A : Arcs E X) (B : Arcs E Y) (k : Y → ℕ) (j : ℕ)
    (Q V : Finset X) (a : Y) :=
  A.sees B (if k a = j then Q ∪ V else V) a

lemma OneBand.band (h : A.OneBand B k Q) (hc : e ∈ A.border Q) (ha : B.Incident a e) :
    k (B.tail e) = k a := by
  rcases incident_iff.mp ha with rfl|rfl
  · rfl
  exact h e hc

variable [DecidableEq E]

lemma Portion.no_change (h : A.Portion B k j Q V) (hk : A.OneBand B k Q)
    (ha : B.Incident a e) : e ∉ A.border (if k a = j then Q ∪ V else V) := by
  by_cases hn : k a = j
  · rw [if_pos hn,border_disj h.1,mem_toggle]
    push Not
    rw [h.2]
    exact ⟨fun hc => ⟨hc,(hk.band hc ha).trans hn⟩,And.left⟩
  rw [if_neg hn,h.2]
  exact fun hc => hn ((hk.band hc.1 ha).symm.trans hc.2)

lemma Portion.color_tail (h : A.Portion B k j Q V) (hk : A.OneBand B k Q)
    (hl : A.Local B) (ha : B.Incident a e) :
    A.color B k j Q V a ↔ (k a = j ∧ A.tail e ∈ Q) ∨ A.tail e ∈ V := by
  rw [color,hl.uniform (fun _ hi => h.no_change hk hi) ha]
  by_cases he : k a = j <;> simp [he]

lemma Portion.on_cut (h : A.Portion B k j Q V) (hk : A.OneBand B k Q)
    (hl : A.Local B) (ha : B.Incident a e) (hc : e ∈ A.border Q) :
    A.color B k j Q V a ↔ k a = j := by
  rw [color,hl.uniform (fun _ hi => h.no_change hk hi) ha]
  have hi := out_border.mp (h.no_change hk ha)
  have ht : A.tail e ∈ Q → A.tail e ∉ V := fun hx => disjoint_left.mp h.1 hx
  have hh : A.head e ∈ Q → A.head e ∉ V := fun hx => disjoint_left.mp h.1 hx
  rw [mem_border] at hc
  by_cases he : k a = j <;> simp only [he,if_true,if_false,mem_union] at hi ⊢ <;> tauto

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialPortion
section
/-!
# A connected packet has its whole perimeter in a single band

The part of its boundary in a given band is even, so it bounds a
set avoiding the packet. Its color, adjusted on the band itself, is
constant along all the retained spokes.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] [DecidableEq Y]
    {j : ℕ} {a b : Y} {k : Y → ℕ} {Q : Finset X}
variable [DecidableEq E] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
omit [DecidableEq Y] in
lemma OneBand.portion (h : A.OneBand B k Q) (g : A.Dual B)
    (hz : A.Zone F Q) (hx : x ∈ Q) (j : ℕ) :
    ∃ V, A.Portion B k j Q V := by
  let S := (A.border Q).filter fun e => k (B.tail e) = j
  have hh : B.LoopSet S := by
    intro p
    let q (a : Y) := if k a = j then p a else 0
    have he : ∑ e ∈ S, B.gradient p e = ∑ e ∈ A.border Q, B.gradient q e := by
      unfold S
      rw [sum_filter]
      refine sum_congr rfl fun e he => ?_
      by_cases hn : k (B.tail e) = j <;> simp [q,gradient,← h e he,hn]
    rw [he]
    exact g.even Q q
  obtain ⟨U,hu⟩ := g.border hh
  have hh : ∃ V, A.border V = S ∧ x ∉ V := by
    by_cases hn : x ∈ U
    · exact ⟨Uᶜ,(border_compl _ _).trans hu,by simpa using hn⟩
    exact ⟨_,hu,hn⟩
  obtain ⟨V,hv,hx'⟩ := hh
  refine ⟨V,disjoint_left.mpr fun y hy hy' => ?_,fun e => by rw [hv]; exact mem_filter⟩
  obtain ⟨e,_,ht,hh',hb⟩ := hz.change hy hx hy' hx'
  have hc : e ∈ A.border V := mem_border.mpr hb
  rw [hv] at hc
  exact mem_border.mp (mem_filter.mp hc).1 (iff_of_true ht hh')
def Clumped (B : Arcs E Y) (H : Finset E) :=
  ∀ a, B.Active H a → ∀ b, B.Active H b → B.Linked H a b

def Aligned (A : Arcs E X) (B : Arcs E Y) (k : Y → ℕ) (H : Finset E) (Q : Finset X) :=
  ∀ e ∈ H, (A.tail e ∈ Q ∨ A.head e ∈ Q) → k (B.tail e) = k (B.head e)

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [DecidableEq E] [DecidableEq Y] in
lemma Aligned.one (h : A.Aligned B k H Q) (hc : A.border Q ⊆ H) :
    A.OneBand B k Q := by
  intro e he
  apply h e (hc he)
  rw [mem_border] at he
  tauto

lemma aligned_band (h : A.Aligned B k H Q) (hc : A.border Q ⊆ H)
    (g : A.Dual B) (hl : A.Local B) (hg : B.Clumped H)
    (hz : A.Zone F Q) (hx : x ∈ Q) (he : e ∈ A.border Q) :
    ∀ f ∈ A.border Q, k (B.tail f) = k (B.tail e) := by
  let i := k (B.tail e)
  have hk := h.one hc
  obtain ⟨V,hv⟩ := hk.portion g hz hx i
  have hh (f : E) (hf : f ∈ H) : A.color B k i Q V (B.tail f) ↔ A.color B k i Q V (B.head f) := by
    rw [hv.color_tail hk hl (Incident.tail B f),hv.color_tail hk hl (Incident.head B f)]
    by_cases ht : A.tail f ∈ Q
    · rw [h f hf (.inl ht)]
    simp [ht]
  intro f hf
  have hi := hg _ (Active.tail B (hc he)) _ (Active.tail B (hc hf)) (A.color B k i Q V) hh
  exact (hv.on_cut hk hl (Incident.tail _ _) hf).mp
    (hi.mp ((hv.on_cut hk hl (Incident.tail _ _) he).mpr rfl))

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialBelow
section
/-!
# Earlier levels avoid packets in this band

Choose one marked site incident to the level root. Along a path in
earlier levels the packet color propagates from that site, since none
of the packet's boundary edges is incident to such a level.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] [DecidableEq Y]
    {j : ℕ} {a b : Y} {k : Y → ℕ} {Q : Finset X}
variable {w : Y} {f : E}
def AtBand (A : Arcs E X) (B : Arcs E Y) (k : Y → ℕ) (Q : Finset X) (j : ℕ) :=
  ∀ e ∈ A.border Q, k (B.tail e) = j ∧ k (B.head e) = j

def Earlier (B : Arcs E Y) (k : Y → ℕ) (j : ℕ) (w a : Y) :=
  k w < j ∧ k a < j ∧ ∃ S, B.Linked S w a ∧
    ∀ e ∈ S, k (B.tail e) < j ∧ k (B.head e) < j

omit [DecidableEq Y] in
lemma AtBand.unique (h : A.AtBand B k Q j) {i : ℕ} (g : A.AtBand B k Q i)
    (he : e ∈ A.border Q) : j = i := (h e he).1.symm.trans (g e he).1

lemma AtBand.away (h : A.AtBand B k Q j) (ha : k a < j)
    (e : E) (he : B.Incident a e) : e ∉ A.border Q := by
  intro hc
  rcases incident_iff.mp he with rfl|rfl
  · exact (Nat.ne_of_lt ha) (h e hc).1
  exact (Nat.ne_of_lt ha) (h e hc).2
lemma AtBand.clear (h : A.AtBand B k Q j) (g : A.Local B)
    (hw : B.Incident w f) (hn : A.tail f ∉ Q) (ha : B.Earlier k j w a) :
    ¬A.sees B Q a := by
  obtain ⟨hl,_,S,hs,hk⟩ := ha
  have he (e : E) (he : e ∈ S) :
      A.sees B Q (B.tail e) ↔ A.sees B Q (B.head e) := by
    exact (g.uniform (h.away (hk e he).1) (Incident.tail _ _)).trans
      (g.uniform (h.away (hk e he).2) (Incident.head _ _)).symm
  exact fun hc => hn ((g.uniform (h.away hl) hw).mp ((hs _ he).mpr hc))

lemma AtBand.clear_edge (h : A.AtBand B k Q j) (g : A.Local B)
    (hw : B.Incident w f) (hn : A.tail f ∉ Q)
    (he : B.Earlier k j w (B.tail e) ∨ B.Earlier k j w (B.head e)) :
    A.tail e ∉ Q ∧ A.head e ∉ Q := by
  have hh : ¬ (A.tail e ∈ Q ∨ A.head e ∈ Q) := by
    intro ht
    rcases he with he|he
    · exact h.clear g hw hn he ⟨e,Incident.tail _ _,ht⟩
    exact h.clear g hw hn he ⟨e,Incident.head _ _,ht⟩
  tauto

lemma Aligned.atBand [Fintype X] [DecidableEq E] [Fintype Y] [Nonempty X] [Nonempty Y]
    (h : A.Aligned B k H Q) (hc : A.border Q ⊆ H)
    (g : A.Dual B) (hl : A.Local B) (hg : B.Clumped H)
    (hz : A.Zone F Q) (hx : x ∈ Q) (he : e ∈ A.border Q) :
    A.AtBand B k Q (k (B.tail e)) := by
  intro f hf
  have hh := aligned_band h hc g hl hg hz hx he f hf
  exact ⟨hh,((h.one hc) f hf).symm.trans hh⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialGrade
section
/-!
# Assigning each packet a band

Different packets sharing an ordinary edge have a common boundary
spoke and therefore the same band. A whole band can be dealt with
independently of every other band.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] {L O J : Finset E} {f : E}
variable [Fintype X] {P Z Q R : Finset X} [DecidableEq E]
variable {m r : ℕ} {a : Y}
variable {l : X → ℕ} {j : ℕ}
variable {k : Y → ℕ} {D I M N : Finset Y}
def Graded (A : Arcs E X) (B : Arcs E Y) (J : Finset E) (U : Finset X)
    (k : Y → ℕ) (l : X → ℕ) :=
  ∀ Q, A.Residue J U Q → ∀ x ∈ Q, A.AtBand B k Q (l x) ∧ ∀ y ∈ Q, l y = l x

omit [DecidableEq E] in
lemma choose_grade
    (hc : ∀ Q, A.Residue J U Q → ∃ j, A.AtBand B k Q j)
    (hn : ∀ Q, A.Residue J U Q → (A.border Q).Nonempty) :
    ∃ l, A.Graded B J U k l := by
  classical
  have hh (x : X) : ∃ j, ∀ Q, A.Residue J U Q → x ∈ Q → A.AtBand B k Q j := by
    by_cases hx : x ∈ U
    · have hq := Residue.atSite A J hx
      obtain ⟨j,hj⟩ := hc _ hq
      exact ⟨j,fun Q hQ he => by rw [← hQ.eq he]; exact hj⟩
    exact ⟨0,fun Q hQ he => (hx (hQ.sub he)).elim⟩
  choose l hl using hh
  refine ⟨l,?_⟩
  intro Q hQ x hx
  obtain ⟨e,he⟩ := hn Q hQ
  exact ⟨hl _ _ hQ hx,fun y hy => (hl _ _ hQ hy).unique (hl _ _ hQ hx) he⟩

omit [DecidableEq E] in
lemma Graded.still (h : A.Graded B J U k l) (hq : A.Residue J U Q)
    (hx : x ∈ Q) (hx' : x ∈ strip U l j) : Q ⊆ strip U l j := by
  intro y hy
  exact mem_strip.mpr ⟨hq.sub hy,((h Q hq x hx).2 y hy).trans (mem_strip.mp hx').2⟩

omit [DecidableEq E] in
lemma Graded.isolated (h : A.Graded B J U k l) (j : ℕ) :
    A.Isolated U (strip U l j) := by
  intro e he hf
  let Q := A.piece (A.internalEdges J U) (A.tail e)
  let R := A.piece (A.internalEdges J U) (A.head e)
  have ht : A.tail e ∈ Q := mem_own _ _ _
  have hh : A.head e ∈ R := mem_own _ _ _
  have hq : A.Residue J U Q := Residue.atSite _ _ he
  have hr : A.Residue J U R := Residue.atSite _ _ hf
  suffices l (A.tail e) = l (A.head e) by simp [mem_strip,he,hf,this]
  by_cases hn : A.head e ∈ Q
  · exact ((h Q hq _ ht).2 _ hn).symm
  have hm : A.tail e ∉ R := fun he' => hn ((hq.same hr ht he').symm ▸ hh)
  have h₁ := (h Q hq _ ht).1 e (mem_border.mpr fun h => hn (h.mp ht))
  have h₂ := (h R hr _ hh).1 e (mem_border.mpr fun h => hm (h.mpr hh))
  exact h₁.1.symm.trans h₂.1

lemma Residue.contract (h : A.Residue J U Q) (hx : x ∈ Q) (hc : A.border Q ⊆ H)
    (hi : ∀ e ∈ J, A.tail e ∈ Q → A.head e ∈ Q → e ∉ H) : A.piece Hᶜ x = Q := by
  refine Finset.Subset.antisymm (piece_of_border (disjoint_left.mpr
    (fun _ he hn => mem_compl.mp hn (hc he))) hx) ?_
  intro y hy
  exact (h.zone (· ∈ A.piece Hᶜ x)
    (fun e he ht hh => piece_step _ _ (mem_compl.mpr (hi e he ht hh)))
    x hx y hy).mp (mem_own _ _ _)

open scoped Classical in
noncomputable def outline (A : Arcs E X) (J : Finset E) (U V : Finset X) : Finset E :=
  univ.filter (fun e => ∃ Q, A.Residue J U Q ∧ Q ⊆ V ∧ e ∈ A.border Q)

lemma mem_outline : e ∈ A.outline J U V ↔ ∃ Q, A.Residue J U Q ∧ Q ⊆ V ∧ e ∈ A.border Q := by
  classical
  simp [outline]

lemma Residue.no_outline (h : A.Residue J U Q) (ht : A.tail e ∈ Q) (hh : A.head e ∈ Q) :
    e ∉ A.outline J U V := by
  intro he
  obtain ⟨R,hr,_,hc⟩ := mem_outline.mp he
  apply mem_border.mp hc
  exact ⟨fun h₁ => (h.same hr ht h₁) ▸ hh,fun h₂ => (h.same hr hh h₂) ▸ ht⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialFit
section
/-!
# Realizing the junction classes of one band

Use only the shallow forest in this band, a connecting tree at
earlier levels, and the perimeters of the packets of the band. The
complementary edges still connect each packet internally.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] {L O J : Finset E} {f : E}
variable [Fintype X] {P Z Q R : Finset X} [DecidableEq E]
variable {m r : ℕ} {a : Y}
variable {l : X → ℕ} {j : ℕ}
variable {k : Y → ℕ} {D I M N : Finset Y}
variable {f : E} {w : Y}
lemma Graded.panel [DecidableEq Y] (h : A.Graded B J U k l)
    (ht : B.BandTree F L (A.internalEdges univ (strip U l j)) M N D r w)
    (hd : B.EndsIn (A.outline J U (strip U l j)) M)
    (hf : Disjoint F J) (hl : ∀ e ∈ L, A.tail e ∉ strip U l j) :
    A.Panel B J U (strip U l j) r (F ∪ L) ((F ∪ L) ∪ A.outline J U (strip U l j)) w := by
  refine ⟨strip_sub ..,h.isolated j,ht.tree,subset_union_left,ht.spans hd,ht.active,?_⟩
  intro x hx
  have hq := Residue.atSite A J (mem_strip.mp hx).1
  have hs := h.still hq (mem_own _ _ _) hx
  have hh : A.piece ((F ∪ L) ∪ A.outline J U (strip U l j))ᶜ x =
      A.piece (A.internalEdges J U) x := by
    refine hq.contract (mem_own _ _ _) (fun e he =>
      mem_union_right _ (mem_outline.mpr ⟨_,hq,hs,he⟩)) ?_
    intro e he ht' hh' hg
    rcases mem_union.mp hg with hg|hg
    · rcases mem_union.mp hg with hg|hg
      · exact disjoint_left.mp hf hg he
      exact hl _ hg (hs ht')
    exact hq.no_outline ht' hh' hg
  rw [hh]
  exact ⟨hq,hs⟩

omit [DecidableEq E] in
lemma Graded.inBand (h : A.Graded B J U k l) (hq : A.Residue J U Q)
    (hx : x ∈ Q) (hx' : x ∈ strip U l j) : A.AtBand B k Q j :=
  (mem_strip.mp hx').2 ▸ (h Q hq x hx).1

omit [DecidableEq E] in
lemma Graded.lower [DecidableEq Y] (h : A.Graded B J U k l) (g : A.Local B)
    (hw : B.Incident w f) (hn : A.tail f ∉ U)
    (he : B.Earlier k j w (B.tail e) ∨ B.Earlier k j w (B.head e)) :
    A.tail e ∉ strip U l j := by
  intro ht
  have hq := Residue.atSite A J (mem_strip.mp ht).1
  have hh := h.inBand hq (mem_own _ _ _) ht
  exact (hh.clear_edge g hw (fun hx => hn (hq.sub hx)) he).1 (mem_own _ _ _)

/-- A connecting tree at the levels up through the bottom of a band. -/
structure BaseTree [DecidableEq Y] (B : Arcs E Y) (k : Y → ℕ) (j : ℕ) (w : Y)
    (M N D : Finset Y) (L : Finset E) : Prop where
  tree : B.EdgeForest L
  lower : B.EndsIn L D
  meet : M ∩ D ⊆ N
  roots : N ⊆ D
  link : ∀ a ∈ D, B.Linked L a w
  prior : ∀ e ∈ L, B.Earlier k j w (B.tail e) ∨ B.Earlier k j w (B.head e)

lemma Graded.fit [DecidableEq Y] (h : A.Graded B J U k l) (g : A.Local B)
    (hw : B.Incident w f) (hn : A.tail f ∉ U)
    (t : B.BaseTree k j w M N D L)
    (hd : B.EndsIn (A.outline J U (strip U l j)) M) (hf : Disjoint F J)
    (hr : B.Rooted N F) (hv : B.EndsIn F M) (hs : ∀ a ∈ M, B.Near F N r a) :
    ∃ F' H' a, A.Panel B J U (strip U l j) r F' H' a := by
  have hh (e : E) (he : e ∈ L) := h.lower g hw hn (t.prior _ he)
  have hc : Disjoint L (A.internalEdges univ (strip U l j)) :=
    disjoint_left.mpr fun e he hi => hh _ he (mem_inside.mp hi).2.1
  exact ⟨_,_,w,h.panel (M := M) (N := N) (D := D) (w := w) (r := r) ⟨hr,t.tree,hv,t.lower,t.meet,t.roots,hs,t.link,hc⟩ hd hf hh⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialFilter
section
/-!
# Restricting a shallow forest to one band

If every edge in the forest stays within a band then a path to
a root lies in the band of its first vertex, up to closed components.
Restricting the edge support gives the same endpoints.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq X] [DecidableEq E] {k : X → ℕ} {j r : ℕ}
def level (V : Finset X) (k : X → ℕ) (j : ℕ) := V.filter (fun x => k x = j)

def bandEdges (A : Arcs E X) (F : Finset E) (k : X → ℕ) (j : ℕ) :=
  F.filter (fun e => k (A.tail e) = j)

def FlatEdges (A : Arcs E X) (F : Finset E) (k : X → ℕ) :=
  ∀ e ∈ F, k (A.tail e) = k (A.head e)

omit [DecidableEq X] [DecidableEq E] in
lemma Rooted.restrict (h : A.Rooted U F) (hu : V ⊆ U) (hf : S ⊆ F) :
    A.Rooted V S := by
  intro T ht hr
  exact h _ (ht.trans hf) (fun p hp => hr p (fun x hx => hp _ (hu hx)))

omit [DecidableEq X] [DecidableEq E] in
lemma FlatEdges.inside (h : A.FlatEdges F k) (s : A.EndsIn F V) (j : ℕ) :
    A.EndsIn (A.bandEdges F k j) (level V k j) := by
  intro e he
  obtain ⟨he,hj⟩ := mem_filter.mp he
  exact ⟨mem_filter.mpr ⟨(s _ he).1,hj⟩,mem_filter.mpr ⟨(s _ he).2,(h e he).symm.trans hj⟩⟩

omit [DecidableEq X] [DecidableEq E] in
lemma FlatEdges.keep (h : A.FlatEdges F k) (hc : A.Near F U r x) (hx : k x = j) :
    A.Near (A.bandEdges F k j) (level U k j) r x := by
  obtain ⟨y,hy,S,hs,hh,ht⟩ := hc
  have he : k y = j := ((hh.linked.mono hs) (fun z => k z = j)
    (fun e he => by rw [h e he])).mp hx
  refine ⟨y,mem_filter.mpr ⟨hy,he⟩,A.bandEdges S k j,
    fun _ hi => mem_filter.mpr ⟨hs (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩,
    ?_,(card_filter_le _ _).trans ht⟩
  intro p
  let q (z : X) := if k z = j then p z else 0
  have hg : ∑ e ∈ A.bandEdges S k j, A.gradient p e = ∑ e ∈ S, A.gradient q e := by
    rw [bandEdges,sum_filter]
    refine sum_congr rfl fun e he => ?_
    by_cases hn : k (A.tail e) = j <;> simp [gradient,q,← h e (hs he), hn]
  rw [hg,hh]
  simp [q,hx,he]

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialScaffold
section
/-!
# A retained radial graph and its shallow forest

The scaffold is independent of the disk being represented once its
bounded list of samples has been chosen. For a proposed list of pins,
the three tests below examine only incidences, connected components,
and their perimeters.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] {L O J : Finset E} {f : E}
variable [Fintype X] {P Z Q R : Finset X} [DecidableEq E]
variable {m r : ℕ} {a : Y}
variable {l : X → ℕ} {j : ℕ}
variable {k : Y → ℕ} {D I M N : Finset Y}
variable {f : E} {w : Y} [DecidableEq Y]
structure Scaffold (B : Arcs E Y) (H F : Finset E) (M N : Finset Y)
    (k : Y → ℕ) (r : ℕ) (w : Y) : Prop where
  group : B.Clumped H
  nodes : B.EndsIn H M
  sub : F ⊆ H
  flat : B.FlatEdges F k
  rooted : B.Rooted N F
  near : ∀ a ∈ M, B.Near F N r a
  base : ∀ j, ∃ D L, B.BaseTree k j w (level M k j) (level N k j) D L

structure PassTest (A : Arcs E X) (B : Arcs E Y) (H F : Finset E) (k : Y → ℕ)
    (f : E) (U : Finset X) : Prop where
  root : A.tail f ∉ U
  align : A.Aligned B k H U
  exits : ∀ Q, A.Residue Fᶜ U Q → (A.border Q \ F).card ≤ 2

lemma Unpinned.support (h : A.Unpinned Hᶜ Z U) (hf : F ⊆ H)
    (hq : A.Residue Fᶜ U Q) : A.border Q ⊆ H := by
  intro e he
  by_contra hn
  have hh := h.move (Linked.edge A (mem_compl.mpr hn))
  apply mem_border.mp he
  by_cases ht : A.tail e ∈ U
  · exact hq.move (mem_compl.mpr fun h => hn (hf h)) ht (hh.mp ht)
  exact iff_of_false (fun hx => ht (hq.sub hx)) (fun hx => ht (hh.mpr (hq.sub hx)))

lemma PassTest.perimeter (t : A.PassTest B H F k f U) (h : B.Scaffold H F M N k r w)
    (hz : A.Unpinned Hᶜ Z U) [Fintype Y] (hd : A.Dual B)
    (hq : A.Residue Fᶜ U Q) : (A.border Q).card ≤ 2 * (2*r+1) := by
  have hh := hz.support h.sub hq
  have hc : ∀ e ∈ A.border Q \ F, B.Near F N r (B.tail e) ∧ B.Near F N r (B.head e) := by
    intro e he
    obtain ⟨hl,hr⟩ := h.nodes _ (hh (mem_sdiff.mp he).1)
    exact ⟨h.near _ hl,h.near _ hr⟩
  exact (h.rooted.length (hd.even Q) hc).trans (Nat.mul_le_mul_right _ (t.exits Q hq))

variable [Fintype Y] [Nonempty X] [Nonempty Y]

lemma PassTest.grade (t : A.PassTest B H F k f U) (h : B.Scaffold H F M N k r w)
    (hz : A.Unpinned Hᶜ Z U) (hd : A.Dual B) (hl : A.Local B) :
    ∃ l, A.Graded B Fᶜ U k l := by
  have hn (Q : Finset X) (hq : A.Residue Fᶜ U Q) : (A.border Q).Nonempty := by
    obtain ⟨x,hx⟩ := hq.ne
    apply nonempty_iff_ne_empty.mpr
    intro he
    exact t.root (hq.sub ((not_sep he hd.left x (A.tail f)).mp hx))
  refine choose_grade ?_ hn
  intro Q hQ
  obtain ⟨e,he⟩ := hn Q hQ
  obtain ⟨x,hx⟩ := hQ.ne
  have ha : A.Aligned B k H Q :=
    fun e he hh => t.align e he (hh.imp (fun ht => hQ.sub ht) (fun ht => hQ.sub ht))
  exact ⟨_,ha.atBand (hz.support h.sub hQ) hd hl h.group hQ.zone hx he⟩

theorem PassTest.panels (t : A.PassTest B H F k f U) (h : B.Scaffold H F M N k r w)
    (hz : A.Unpinned Hᶜ Z U) (hd : A.Dual B) (hl : A.Local B) (hw : B.Incident w f) :
    ∃ l, A.Panels B Fᶜ U l r (2*(2*r+1)) := by
  obtain ⟨l,hg⟩ := t.grade h hz hd hl
  refine ⟨l,fun _ => t.perimeter h hz hd,?_⟩
  intro j
  obtain ⟨D,L,ht⟩ := h.base j
  have hh : B.EndsIn (A.outline Fᶜ U (strip U l j)) (level M k j) := by
    intro e he
    obtain ⟨Q,hq,hs,hb⟩ := mem_outline.mp he
    obtain ⟨x,hx⟩ := hq.ne
    obtain ⟨ha,hb'⟩ := hg.inBand hq hx (hs hx) e hb
    obtain ⟨h₁,h₂⟩ := h.nodes _ (hz.support h.sub hq hb)
    exact ⟨mem_filter.mpr ⟨h₁,ha⟩,mem_filter.mpr ⟨h₂,hb'⟩⟩
  have hs : B.bandEdges F k j ⊆ F := filter_subset _ _
  refine hg.fit hl hw t.root ht hh (disjoint_left.mpr fun _ he hf => mem_compl.mp hf (hs he))
    (h.rooted.restrict (filter_subset _ _) hs) (h.flat.inside (h.nodes.sub h.sub) j) ?_
  intro a ha
  obtain ⟨ha,hk⟩ := mem_filter.mp ha
  exact h.flat.keep (h.near _ ha) hk

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialSample
section
/-!
# A bounded list of site marks passes all the local tests

Count the retained crossing spokes, the roots of the shallow forest,
the root site, a prescribed site and a centroid. This bounds the
size of a list of marks, independently of the size of the graph.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] {L O J : Finset E} {f : E}
variable [Fintype X] {P Z Q R : Finset X} [DecidableEq E]
variable {m r : ℕ} {a : Y}
variable {l : X → ℕ} {j : ℕ}
variable {k : Y → ℕ} {D I M N : Finset Y}
variable {f : E} {w : Y} [DecidableEq Y]
variable {G : Type*} {d : G → X} {P' : Finset G}
def crossings (B : Arcs E Y) (H : Finset E) (k : Y → ℕ) :=
  H.filter fun e => k (B.tail e) ≠ k (B.head e)

omit [Fintype E] [Fintype X] [DecidableEq E] [DecidableEq Y] in
lemma aligned_if_marked (hh : A.caps (B.crossings H k) ⊆ Z)
    (hd : Disjoint U Z) : A.Aligned B k H U := by
  intro e he hx
  by_contra ht
  have hh' := caps_marked hh hd (mem_filter.mpr ⟨he,ht⟩)
  exact hx.elim hh'.1 hh'.2

omit [Fintype E] in
lemma Scaffold.span (h : B.Scaffold H F M N k r w) :
    ∃ T, F ⊆ T ∧ T ⊆ H ∧ B.EdgeForest T ∧ B.Spans T H ∧ (T \ F).card ≤ N.card := by
  have hs : B.Supported H F N := by
    intro a ha
    obtain ⟨b,hb,S,hs,hh,_⟩ := h.near a (h.nodes.active ha)
    exact ⟨b,hb,hh.linked.mono hs⟩
  obtain ⟨T,ht,ht',htf,hts,hc⟩ := h.rooted.forest.grow h.sub hs
  exact ⟨T,ht,ht',htf,hts,by rw [card_sdiff_of_subset ht]; omega⟩

def guessBound (p q : ℕ) := markBound (2*q + 2*p + 3)

variable [Fintype Y] [Nonempty X] [Nonempty Y]

theorem Scaffold.marks (h : B.Scaffold H F M N k r w) (g : A.Dual B)
    (x : X) (f : E) (d : G → X) (P' : Finset G)
    {p q : ℕ} (hn : N.card ≤ p) (hc : (B.crossings H k).card ≤ q) :
    ∃ Z, x ∈ Z ∧ Z.card ≤ guessBound p q ∧
      ∀ U, A.Unpinned Hᶜ Z U → A.PassTest B H F k f U ∧ A.Light Fᶜ U d P' := by
  obtain ⟨T,ht,ht',htf,hts,htc⟩ := h.span
  let L := B.crossings H k
  let P := insert x (insert (A.tail f) (A.caps L))
  have hs : P.card ≤ 2*q+2 := by
    have hh := A.cap_card L
    have hh' : L.card ≤ q := hc
    exact (card_insert_le _ _).trans
      ((Nat.add_le_add_right (card_insert_le _ _) 1).trans (by omega))
  obtain ⟨Z,hz,hs',hg⟩ := (g.skeleton htf ht' hts).mark ht P d P'
  refine ⟨Z,hz (mem_insert_self _ _),hs'.trans (markBound_mono (by omega)),?_⟩
  intro U hu
  obtain ⟨ha,hb⟩ := hg U hu
  refine ⟨⟨disjoint_right.mp hu.disj (hz (mem_insert.mpr (.inr (mem_insert_self _ _)))),
    aligned_if_marked ?_ hu.disj,ha⟩,hb⟩
  exact ((subset_insert _ _).trans (subset_insert _ _)).trans hz

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialDivide
section
/-!
# Selecting a shift of the distance bands

For fixed height h, the two ends of an edge can be in different
bands for at most one shift in the range from 0 to h minus 1.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable {i j h n m p q : ℕ} {d : X → ℕ}
def bands (d : X → ℕ) (h q : ℕ) (x : X) := (d x + q) / h

def floorLevel (h q j : ℕ) := j*h - q

lemma land (hh : 0 < h) (he : bands d h q x = j) :
    floorLevel h q j ≤ d x ∧ d x < floorLevel h q j + h := by
  have he₁ : j*h ≤ d x + q := (Nat.le_div_iff_mul_le hh).mp he.ge
  have he₂ : d x + q < (j+1)*h := (Nat.div_lt_iff_lt_mul hh).mp
    (show (d x + q) / h < j+1 from he.trans_lt (Nat.lt_succ_self j))
  rw [Nat.add_mul,one_mul] at he₂
  unfold floorLevel
  omega

lemma bottom (hh : 0 < h) (hq : q < h) :
    (floorLevel h q j + q) / h = j := by
  refine le_antisymm ?_ ((Nat.le_div_iff_mul_le hh).mpr ?_)
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hh,Nat.succ_mul]
    unfold floorLevel
    omega
  unfold floorLevel
  omega

lemma before (hh : 0 < h) (hn : n < floorLevel h q j) :
    (n+q) / h < j := by
  rw [Nat.div_lt_iff_lt_mul hh]
  unfold floorLevel at hn
  omega

lemma same_band (hh : 0 < h) (he : (n+q) / h = j)
    (hl : floorLevel h q j ≤ m) (hm : m ≤ n) : (m+q) / h = j := by
  refine le_antisymm ((Nat.div_le_div_right (Nat.add_le_add_right hm _)).trans he.le) ?_
  rw [Nat.le_div_iff_mul_le hh]
  unfold floorLevel at hl
  omega

lemma crossed_at (hh : 0 < h) (h₁ : n ≤ m) (h₂ : m ≤ n+1)
    (hc : (n+q)/h ≠ (m+q)/h) : m+q = ((m+q)/h)*h := by
  have ht : (n+q)/h ≤ (m+q)/h := Nat.div_le_div_right (Nat.add_le_add_right h₁ q)
  have hl := (Nat.div_lt_iff_lt_mul hh).mp (lt_of_le_of_ne ht hc)
  have hu := (Nat.le_div_iff_mul_le hh).mp (le_refl ((m+q)/h))
  omega

lemma shift_unique (hh : 0 < h) (hp : p < h) (hq : q < h)
    (h₁ : n ≤ m) (h₂ : m ≤ n+1)
    (hc : (n+p)/h ≠ (m+p)/h) (hd : (n+q)/h ≠ (m+q)/h) : p = q := by
  have he := crossed_at hh h₁ h₂ hc
  have hf := crossed_at hh h₁ h₂ hd
  rcases lt_trichotomy ((m+p)/h) ((m+q)/h) with ht|ht|ht
  · have := Nat.mul_le_mul_right h (Nat.succ_le_of_lt ht)
    rw [Nat.succ_mul] at this
    omega
  · rw [ht] at he
    omega
  have := Nat.mul_le_mul_right h (Nat.succ_le_of_lt ht)
  rw [Nat.succ_mul] at this
  omega

def Lipschitz (A : Arcs E X) (d : X → ℕ) :=
  ∀ e, d (A.tail e) ≤ d (A.head e) + 1 ∧ d (A.head e) ≤ d (A.tail e) + 1

lemma Lipschitz.unique (hd : A.Lipschitz d) (hp : p < h) (hq : q < h)
    (h₁ : e ∈ A.crossings S (bands d h p)) (h₂ : e ∈ A.crossings S (bands d h q)) :
    p = q := by
  have hh : 0 < h := by omega
  rcases le_total (d (A.tail e)) (d (A.head e)) with h|h
  · exact shift_unique hh hp hq h (hd e).2 (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
  exact shift_unique hh hp hq h (hd e).1 (Ne.symm (mem_filter.mp h₁).2)
    (Ne.symm (mem_filter.mp h₂).2)

lemma Lipschitz.choose_shift [DecidableEq E] (hd : A.Lipschitz d) (S : Finset E)
    (hh : 0 < h) : ∃ q < h, h * (A.crossings S (bands d h q)).card ≤ S.card := by
  let C := fun q => A.crossings S (bands d h q)
  have he : ∀ I ⊆ range h, (∑ q ∈ I, (C q).card) ≤ S.card := by
    intro I hi
    have hu : I.biUnion C ⊆ S := by
      intro e he
      obtain ⟨q,_,hq⟩ := mem_biUnion.mp he
      exact (mem_filter.mp hq).1
    have hp : (I : Set ℕ).PairwiseDisjoint C := by
      intro p hp q hq hn
      exact disjoint_left.mpr fun _ h₁ h₂ =>
        hn (hd.unique (mem_range.mp (hi hp)) (mem_range.mp (hi hq)) h₁ h₂)
    have := card_le_card hu
    rwa [card_biUnion hp] at this
  obtain ⟨q,hq,hmin⟩ := (range h).exists_min_image (fun q => (C q).card) ⟨0,mem_range.mpr hh⟩
  have ht := sum_le_sum hmin
  simp only [sum_const,card_range,smul_eq_mul] at ht
  exact ⟨q,mem_range.mp hq,ht.trans (he _ (Finset.Subset.refl _))⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialRoad
section
/-!
# Levels from a single root

A parent always goes one level down. The tree used to link the
roots of a band consists of strict earlier levels and those roots.
Other vertices at the bottom level are excluded.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq E] {n m r h : ℕ} {k d : X → ℕ}
variable [DecidableEq X] [Fintype X] {p : X → E} {i j q : ℕ} [Fintype E]
structure Road (A : Arcs E X) (z : X) (d : X → ℕ) (p : X → E) : Prop where
  start : d z = 0
  lip : A.Lipschitz d
  prev : ∀ x, x ≠ z → ∃ y, A.Step (p x) x y ∧ d y + 1 = d x

omit [Fintype X] in
lemma Connected.road [Nonempty E] (g : A.Connected) (z : X) :
    ∃ p, A.Road z (A.depth univ {z}) p := by
  obtain ⟨p,hp⟩ := parents_exist A univ {z}
  refine ⟨p,depth_zero.mpr (mem_singleton_self _),?_,?_⟩
  · intro e
    have hh : A.Step e (A.tail e) (A.head e) := .inl ⟨rfl,rfl⟩
    exact ⟨hh.lipschitz (mem_univ _) _,hh.symm.lipschitz (mem_univ _) _⟩
  intro x hx
  obtain ⟨_,y,he,ht⟩ := hp x (g.depth z x).cap (by simpa using hx)
  exact ⟨y,he,le_antisymm ht (he.lipschitz (mem_univ _) _)⟩

omit [DecidableEq E] [DecidableEq X] [Fintype X] in
lemma Road.earlier (g : A.Road z d p) (hh : 0 < h) (hx : d x < floorLevel h q j) :
    A.Earlier (bands d h q) j z x := by
  let V := (univ : Finset E).filter fun e =>
    d (A.tail e) < floorLevel h q j ∧ d (A.head e) < floorLevel h q j
  have he (y : X) (hy : d y < floorLevel h q j) : A.Linked V z y := by
    generalize hm : d y = m
    induction m using Nat.strong_induction_on generalizing y with
    | h m ih =>
      by_cases hn : y = z
      · subst y
        exact Linked.refl _ _ _
      obtain ⟨b,hb,hb'⟩ := g.prev y hn
      have hl := ih (d b) (by omega) b (by omega) rfl
      have hv : p y ∈ V := by
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rcases hb with ⟨ht,hh⟩|⟨ht,hh⟩ <;> rw [ht,hh] <;> omega
      refine hl.trans ?_
      have hg := Linked.edge A hv
      rcases hb with ⟨ht,hh⟩|⟨ht,hh⟩ <;> rw [ht,hh] at hg
      · exact hg.symm
      exact hg
  refine ⟨before hh (by rw [g.start]; omega),before hh hx,V,he _ hx,?_⟩
  intro e he
  exact ⟨before hh (mem_filter.mp he).2.1,before hh (mem_filter.mp he).2.2⟩

def Grounded (d : X → ℕ) (h q : ℕ) (U : Finset X) :=
  ∀ x ∈ U, d x = floorLevel h q (bands d h q x)

lemma Road.base (g : A.Road z d p) (hh : 0 < h) (V : Finset X)
    (hu : Grounded d h q U) (j : ℕ) :
    ∃ D L, A.BaseTree (bands d h q) j z (level V (bands d h q) j)
      (level U (bands d h q) j) D L := by
  let k := bands d h q
  let W := level U k j
  let D := univ.filter (fun x => d x < floorLevel h q j ∨ x ∈ W)
  have hd (x : X) (hx : x ∈ D) : d x ≤ floorLevel h q j := by
    rcases (mem_filter.mp hx).2 with hx|hx
    · exact hx.le
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact (hu x hx).le.trans (by rw [show bands d h q x = j from he])
  have ht : A.Routing univ D {z} d p := by
    refine ⟨fun _ _ _ => mem_univ _,?_⟩
    intro x hx hn
    obtain ⟨y,he,ha⟩ := g.prev x (by simpa using hn)
    have := hd _ hx
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,.inl (by omega)⟩,by omega,he⟩
  refine ⟨D,parents p D {z},ht.descent.rooted.forest,ht.internal,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    have := (land hh (mem_filter.mp hx).2).1
    exact ((mem_filter.mp hx').2).resolve_left (not_lt.mpr this)
  · exact fun _ hx => mem_filter.mpr ⟨mem_univ _,.inr hx⟩
  · intro x hx
    obtain ⟨y,hy,S,hs,hg,_⟩ := ht.path hx
    rw [mem_singleton.mp hy] at hg
    exact hg.linked.mono hs
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  obtain ⟨y,hs,hy⟩ := g.prev x (by simpa using hn)
  have := hd _ hx
  have he := g.earlier (x := y) (q := q) (j := j) hh (by omega)
  rcases hs with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]
  · exact .inr he
  exact .inl he

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialRetain
section
/-!
# Building a scaffold from within-band balls

The only crossing spokes retained are the specified ones. On the
other spokes we keep the subgraph induced by the distance test.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq E] {n m r h : ℕ} {k d : X → ℕ}
variable [DecidableEq X] [Fintype X] {p : X → E} {i j q : ℕ} [Fintype E]
variable {k : X → ℕ} {L C : Finset E} {t : X → E}
def flat (A : Arcs E X) (k : X → ℕ) :=
  univ.filter fun e => k (A.tail e) = k (A.head e)

omit [Fintype X] [DecidableEq X] [DecidableEq E] in
lemma mem_flat : e ∈ A.flat k ↔ k (A.tail e) = k (A.head e) := by
  simp [flat]

def retain (A : Arcs E X) (k : X → ℕ) (C : Finset E) (V : Finset X) :=
  C ∪ A.internalEdges (A.flat k) V

omit [Fintype X] in
lemma retain_parts : e ∈ A.retain k C V ↔ e ∈ C ∨
    e ∈ A.flat k ∧ A.tail e ∈ V ∧ A.head e ∈ V := by
  rw [retain,mem_union,mem_inside]

omit [Fintype X] in
lemma retain_add (he : e ∈ A.flat k) (ht : A.tail e ∈ V) (hh : A.head e ∈ V) :
    e ∈ A.retain k C V := retain_parts.mpr (.inr ⟨he,ht,hh⟩)

omit [Fintype X] in
lemma retain_within (hc : A.EndsIn C V) : A.EndsIn (A.retain k C V) V := by
  intro e he
  rcases retain_parts.mp he with he|he
  · exact hc _ he
  exact he.2

omit [Fintype X] in
lemma retain_cross (A : Arcs E X) (k : X → ℕ) (C : Finset E) (V : Finset X) :
    A.crossings (A.retain k C V) k ⊆ C := by
  intro e he
  obtain ⟨he,hx⟩ := mem_filter.mp he
  exact (retain_parts.mp he).resolve_right (fun h => hx (mem_flat.mp h.1))

def Admissible (A : Arcs E X) (d : X → ℕ) (h q : ℕ) (U : Finset X)
    (C : Finset E) (r : ℕ) : Prop :=
  let k := bands d h q
  let V := A.wave (A.flat k) U r
  Grounded d h q U ∧ A.EndsIn C V ∧ A.Clumped (A.retain k C V)

lemma Road.scaffold (g : A.Road z d p) (hh : 0 < h) (ha : A.Admissible d h q U C r)
    (hp : A.Points (A.flat (bands d h q)) U t) :
    let k := bands d h q
    let V := A.wave (A.flat k) U r
    A.Scaffold (A.retain k C V) (parents t V U) V U k r z := by
  intro k V
  have ht := hp.routes r
  refine ⟨ha.2.2,retain_within ha.2.1,?_,?_,ht.descent.rooted,?_,g.base hh V ha.1⟩
  · intro e he
    exact retain_add (ht.sub he) (ht.internal _ he).1 (ht.internal _ he).2
  · exact fun _ he => mem_flat.mp (ht.sub he)
  intro x hx
  exact (ht.path hx).inc (mem_wave.mp hx).depth_le_bound

omit [Fintype X] in
lemma retained_support (hn : ∀ x, A.Active S x → x ∈ V) :
    S ⊆ A.retain k (A.crossings S k) V := by
  intro e he
  by_cases ht : k (A.tail e) = k (A.head e)
  · exact retain_add (mem_flat.mpr ht) (hn _ (Active.tail _ he)) (hn _ (Active.head _ he))
  exact retain_parts.mpr (.inl (mem_filter.mpr ⟨he,ht⟩))

lemma Clumped.retain (hc : A.Clumped S)
    (hn : ∀ x, A.Active S x → x ∈ A.wave (A.flat k) U r)
    (hu : ∀ y ∈ U, ∃ x, A.Active S x ∧ A.Close (A.flat k) r x y) :
    A.Clumped (A.retain k (A.crossings S k) (A.wave (A.flat k) U r)) := by
  let V := A.wave (A.flat k) U r
  let L := A.crossings S k
  let H := A.retain k L V
  have hh : A.EndsIn H V := retain_within (fun e he =>
    ⟨hn _ (Active.tail A (mem_filter.mp he).1),hn _ (Active.head A (mem_filter.mp he).1)⟩)
  have he (x : X) (hx : A.Active H x) : ∃ y, A.Active S y ∧ A.Linked H x y := by
    obtain ⟨z,hz,hg⟩ := near_iff_close.mp (mem_wave.mp (hh.active hx))
    obtain ⟨y,hy,hg'⟩ := hu _ hz
    have hs : ∀ e ∈ A.flat k, A.tail e ∈ V → A.head e ∈ V → e ∈ H :=
      fun _ he ht hh => retain_add he ht hh
    exact ⟨y,hy,(hg.chain hz le_rfl hs).trans (hg'.chain hz le_rfl hs).symm⟩
  intro a ha b hb
  obtain ⟨x,hx,hl⟩ := he a ha
  obtain ⟨y,hy,hr⟩ := he b hb
  exact hl.trans (((hc x hx y hy).mono (retained_support hn)).trans hr.symm)

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialNet
section
/-!
# A small set of samples in a connected radial support

The sample set already contains one anchor and both ends of all
forbidden steps. If an active vertex lies farther than twice h from
the samples, the h-ball about it contains h edges of the support.
This proof only uses connectivity, not a chosen circuit order.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq E] {n m r h : ℕ} {k d : X → ℕ}
variable {P : Finset X} {D I L : Finset E}
omit [DecidableEq E] in
lemma Clumped.advance (hc : A.Clumped S) (hx : A.Active S x) (hy : A.Active S y)
    (P : X → Prop) (hp : P x) (hn : ¬P y) :
    ∃ e ∈ S, ∃ u v, A.Step e u v ∧ P u ∧ ¬P v := by
  by_contra ht
  apply hn
  refine (hc x hx y hy P ?_).mp hp
  intro e he
  constructor
  · intro hh
    by_contra hg
    exact ht ⟨e,he,_,_,.inl ⟨rfl,rfl⟩,hh,hg⟩
  intro hh
  by_contra hg
  exact ht ⟨e,he,_,_,.inr ⟨rfl,rfl⟩,hh,hg⟩

omit [DecidableEq E] in
lemma Step.active (h : A.Step e x y) (he : e ∈ S) : A.Active S x ∧ A.Active S y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨Active.tail _ he,Active.head _ he⟩
  exact ⟨Active.head _ he,Active.tail _ he⟩

def Stopped (A : Arcs E X) (S D : Finset E) (P : Finset X) :=
  ∀ e ∈ S, e ∉ D → A.tail e ∈ P ∧ A.head e ∈ P

omit [DecidableEq E] in
lemma Stopped.inc (h : A.Stopped S D P) (hs : P ⊆ U) : A.Stopped S D U :=
  fun e he hd => ⟨hs (h e he hd).1,hs (h e he hd).2⟩

omit [DecidableEq E] in
lemma Stopped.ok (h : A.Stopped S D P) (he : e ∈ S)
    (hg : A.Step e x y) (hx : x ∉ P) : e ∈ D := by
  by_contra hd
  rcases hg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hx (h e he hd).1
  exact hx (h e he hd).2

/-- Exhibit a charge of n distinct edges in the n-ball. -/
lemma Clumped.charge (hc : A.Clumped S) (hx : A.Active S x) (hy : A.Active S y)
    (hp : y ∈ P) (hs : A.Stopped S D P) (hn : ¬A.Near D P n x) :
    ∃ T ⊆ S, T.card = n ∧ ∀ e ∈ T, A.Close D n x (A.tail e) ∧ A.Close D n x (A.head e) := by
  induction n with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ n ih =>
    have hm : ¬A.Near D P n x := fun h => hn (h.inc (Nat.le_succ n))
    obtain ⟨T,ht,htc,ht'⟩ := ih hm
    have hh : ¬A.Close D n x y := fun h => hm (near_iff_close.mpr ⟨y,hp,h⟩)
    obtain ⟨e,he,u,v,huv,hu,hv⟩ := hc.advance hx hy _ (Close.refl _ _ _ _) hh
    have hn' : u ∉ P := fun h => hm (near_iff_close.mpr ⟨u,h,hu⟩)
    have hd := hs.ok he huv hn'
    have hne : e ∉ T := by
      intro hi
      rcases huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hv (ht' _ hi).2
      exact hv (ht' _ hi).1
    refine ⟨insert e T,insert_subset he ht,by rw [card_insert_of_notMem hne,htc],?_⟩
    intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · have h₁ := hu.inc (Nat.le_succ n)
      have h₂ := hu.join (huv.close hd)
      rcases huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨h₁,h₂⟩
      exact ⟨h₂,h₁⟩
    exact ⟨(ht' _ hf).1.inc (Nat.le_succ n),(ht' _ hf).2.inc (Nat.le_succ n)⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialCover
section
/-!
# Bounded sampling by a packing argument

Maximize the size of an affordable sample set. Adding an uncovered
vertex pays for itself with h previously uncharged edges.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq E] {n m r h : ℕ} {k d : X → ℕ}
variable {P : Finset X} {D I L : Finset E}
variable [DecidableEq X]
open scoped Classical in
noncomputable def charged (A : Arcs E X) (S D : Finset E) (P : Finset X) (h : ℕ) :=
  S.filter fun e => A.Near D P h (A.tail e)

omit [DecidableEq X] [DecidableEq E] in
lemma mem_charged : e ∈ A.charged S D P h ↔ e ∈ S ∧ A.Near D P h (A.tail e) := by
  classical
  simp [charged]

lemma Clumped.more (hc : A.Clumped S) (hx : A.Active S x) (hy : A.Active S y)
    (hp : y ∈ P) (hs : A.Stopped S D P) (hn : ¬A.Near D P (2*h) x) :
    (A.charged S D P h).card + h ≤ (A.charged S D (insert x P) h).card := by
  obtain ⟨T,ht,htc,ht'⟩ := hc.charge hx hy hp hs (n := h) (fun hg => hn (hg.inc (by omega)))
  have hd : Disjoint (A.charged S D P h) T := by
    refine disjoint_left.mpr fun e he hf => hn ?_
    rw [two_mul]
    exact (ht' e hf).1.near (mem_charged.mp he).2
  have hh : A.charged S D P h ∪ T ⊆ A.charged S D (insert x P) h := by
    intro e he
    rw [mem_charged]
    rcases mem_union.mp he with hi|hi
    · obtain ⟨he,hg⟩ := mem_charged.mp hi
      exact ⟨he,hg.sub (subset_insert _ _)⟩
    exact ⟨ht hi,near_iff_close.mpr ⟨x,mem_insert_self _ _,(ht' _ hi).1.symm⟩⟩
  have := card_le_card hh
  rwa [card_union_of_disjoint hd,htc] at this

theorem Clumped.net [Fintype X] (hc : A.Clumped S) (hp : y ∈ P)
    (ha : ∀ x ∈ P, A.Active S x) (hs : A.Stopped S D P) (h : ℕ) :
    ∃ U, P ⊆ U ∧ (∀ x ∈ U, A.Active S x) ∧ h * U.card ≤ h * P.card + S.card ∧
      ∀ x, A.Active S x → A.Near D U (2*h) x := by
  classical
  let good (U : Finset X) := P ⊆ U ∧ (∀ x ∈ U, A.Active S x) ∧
    h * U.card ≤ h * P.card + (A.charged S D U h).card
  let C := (univ : Finset X).powerset.filter good
  have he (U : Finset X) : U ∈ C ↔ good U := by simp [C]
  have hh : P ∈ C := (he _).mpr ⟨Finset.Subset.refl _,ha,Nat.le_add_right _ _⟩
  obtain ⟨U,hu,hmax⟩ := C.exists_max_image Finset.card ⟨P,hh⟩
  obtain ⟨hsu,hau,hcu⟩ := (he U).mp hu
  have hle : (A.charged S D U h).card ≤ S.card := card_filter_le _ _
  refine ⟨U,hsu,hau,by omega,?_⟩
  intro x hx
  by_contra hn
  have hne : x ∉ U := fun h => hn (Near.self _ _ _ h)
  have hc' := hc.more hx (ha _ hp) (hsu hp) (hs.inc hsu) hn
  have hm : insert x U ∈ C := by
    refine (he _).mpr ⟨hsu.trans (subset_insert _ _),?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hx
      exact hau _ hz
    rw [card_insert_of_notMem hne,Nat.mul_add,Nat.mul_one]
    omega
  have := hmax _ hm
  rw [card_insert_of_notMem hne] at this
  omega

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialProject
section
/-!
# Projecting the samples onto their band bottoms

The number of roots is at most the number of samples. Each projection
costs fewer than h steps in its band, leaving 2h for the sample net.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq E] {n m r h : ℕ} {k d : X → ℕ}
variable [DecidableEq X] [Fintype X] {p : X → E} {i j q : ℕ} [Fintype E]
variable {k : X → ℕ} {L C : Finset E} {t : X → E}
variable {P : Finset X}
omit [Fintype X] [DecidableEq X] in
lemma Road.descend (g : A.Road z d p) (hh : 0 < h) (hb : bands d h q x = j) :
    ∃ y, bands d h q y = j ∧ d y = floorLevel h q j ∧
      A.Close (A.flat (bands d h q)) (d x - floorLevel h q j) x y := by
  generalize he : d x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have hl := (land hh hb).1
    by_cases hn : d x = floorLevel h q j
    · exact ⟨x,hb,hn,Close.refl _ _ _ _⟩
    have hx : x ≠ z := by
      intro hx
      subst x
      have := g.start
      omega
    obtain ⟨b,hb',ht⟩ := g.prev x hx
    have hi : bands d h q b = j := same_band hh hb (by omega) (by omega)
    obtain ⟨y,hy,hy',hg⟩ := ih (d b) (by omega) hi rfl
    have hf : p x ∈ A.flat (bands d h q) := by
      rw [mem_flat]
      rcases hb' with ⟨hl,hr⟩|⟨hl,hr⟩ <;> rw [hl,hr,hb,hi]
    exact ⟨y,hy,hy',((hb'.close hf).join hg).inc (by omega)⟩

omit [Fintype X] [DecidableEq X] in
lemma Road.project (g : A.Road z d p) (hh : 0 < h) (q : ℕ) (x : X) :
    ∃ y, d y = floorLevel h q (bands d h q y) ∧ A.Close (A.flat (bands d h q)) h x y := by
  obtain ⟨y,hy,hy',hs⟩ := g.descend (q := q) hh (rfl : bands d h q x = _)
  have := (land hh (rfl : bands d h q x = _)).2
  exact ⟨y,by rw [hy,hy'],hs.inc (by omega)⟩

lemma Road.close_samples (g : A.Road z d p) (hh : 0 < h) (hc : A.Clumped S)
    (ha : ∀ x ∈ P, A.Active S x)
    (hn : ∀ x, A.Active S x → A.Near (A.flat (bands d h q)) P (2*h) x) :
    let k := bands d h q
    ∃ U, U.card ≤ P.card ∧ A.Admissible d h q U (A.crossings S k) (3*h) ∧
      S ⊆ A.retain k (A.crossings S k) (A.wave (A.flat k) U (3*h)) := by
  intro k
  choose b hb using g.project hh q
  let U := P.image b
  let V := A.wave (A.flat k) U (3*h)
  have he (x : X) (hx : A.Active S x) : x ∈ V := by
    obtain ⟨y,hy,hs⟩ := near_iff_close.mp (hn x hx)
    exact mem_wave.mpr (near_iff_close.mpr
      ⟨b y,mem_image_of_mem b hy,(hs.join (hb y).2).inc (by omega)⟩)
  have hh' (y : X) (hy : y ∈ U) : ∃ x, A.Active S x ∧ A.Close (A.flat k) (3*h) x y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,ha x hx,(hb x).2.inc (by omega)⟩
  refine ⟨U,card_image_le,⟨?_,?_,hc.retain he hh'⟩,retained_support he⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact (hb x).1
  intro e he'
  have hs := (mem_filter.mp he').1
  exact ⟨he _ (Active.tail _ hs),he _ (Active.head _ hs)⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialSelect
section
/-!
# Bounded parameters for the retained graph

If the support has at most c times h edges, use at most c crossing
spokes and at most 3c+1 roots. This includes the prescribed start
and both ends of all crossing spokes.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq E] {n m r h : ℕ} {k d : X → ℕ}
variable [DecidableEq X] [Fintype X] {p : X → E} {i j q : ℕ} [Fintype E]
variable {k : X → ℕ} {L C : Finset E} {t : X → E}
variable {c : ℕ}
omit [Fintype X] [DecidableEq E] in
lemma initial_samples (hx : A.Active S z) (k : X → ℕ) :
    let P := insert z (A.caps (A.crossings S k))
    (∀ x ∈ P, A.Active S x) ∧ A.Stopped S (A.flat k) P := by
  intro P
  constructor
  · intro x hx'
    rcases mem_insert.mp hx' with rfl|hs
    · exact hx
    rcases mem_union.mp hs with hh|hh
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hh
      exact Active.tail A (mem_filter.mp he).1
    obtain ⟨e,he,rfl⟩ := mem_image.mp hh
    exact Active.head A (mem_filter.mp he).1
  intro e he hn
  have hc : e ∈ A.crossings S k := mem_filter.mpr ⟨he,mt mem_flat.mpr hn⟩
  exact ⟨mem_insert.mpr (.inr (mem_union_left _ (mem_image_of_mem _ hc))),
    mem_insert.mpr (.inr (mem_union_right _ (mem_image_of_mem _ hc)))⟩

lemma sample_count {a b s : ℕ} (hh : 0 < h) (ha : a ≤ 2*c+1)
    (hb : h*b ≤ h*a+s) (hs : s ≤ h*c) : b ≤ 3*c+1 := by
  refine le_trans (b := a+c) ?_ (by omega)
  apply Nat.le_of_mul_le_mul_left _ hh
  rw [Nat.mul_add]
  omega

theorem Road.cover (g : A.Road z d p) (hh : 0 < h) (hx : A.Active S z)
    (hc : A.Clumped S) (hs : S.card ≤ h*c) :
    ∃ (q : ℕ) (C : Finset E) (U : Finset X), q < h ∧ C.card ≤ c ∧ U.card ≤ 3*c+1 ∧
      A.Admissible d h q U C (3*h) ∧
      S ⊆ A.retain (bands d h q) C (A.wave (A.flat (bands d h q)) U (3*h)) := by
  obtain ⟨q,hq,hc'⟩ := g.lip.choose_shift S hh
  let k := bands d h q
  let C := A.crossings S k
  have he : C.card ≤ c := Nat.le_of_mul_le_mul_left (hc'.trans hs) hh
  obtain ⟨ha,hp⟩ := initial_samples hx k
  obtain ⟨V,_,hv',hvc,hn⟩ := hc.net (mem_insert_self _ _) ha hp h
  obtain ⟨U,hu,hg,hg'⟩ := g.close_samples hh hc hv' hn
  refine ⟨q,C,U,hq,he,hu.trans (sample_count hh ?_ hvc hs),hg,hg'⟩
  have hh' := A.cap_card C
  change (insert z (A.caps C)).card ≤ 2*c+1
  exact (card_insert_le _ _).trans (by omega)

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialCircuit
section
/-!
# Active vertices of the radial boundary of a disk are connected

Restrict the even boundary to one radial component. It remains
even, so is another site cut. A cut inside a disk boundary can
only be empty or the whole boundary.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] [DecidableEq Y]
    {j : ℕ} {a b : Y} {k : Y → ℕ} {Q : Finset X}
def DiskSide (A : Arcs E X) (U : Finset X) [Fintype X] :=
  U.Nonempty ∧ Uᶜ.Nonempty ∧ A.Zone univ U ∧ A.Zone univ Uᶜ

variable [Fintype X]

lemma DiskSide.mono (h : A.DiskSide U) (hv : A.border V ⊆ A.border U) :
    ∀ x ∈ U, ∀ y ∈ U, x ∈ V ↔ y ∈ V := by
  apply h.2.2.1 (· ∈ V)
  intro e _ ht hh
  exact out_border.mp (fun he => mem_border.mp (hv he) (iff_of_true ht hh))

lemma DiskSide.compl (h : A.DiskSide U) : A.DiskSide Uᶜ := by
  unfold DiskSide
  rw [compl_compl]
  exact ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

lemma border_ends (V : Finset X)
    (he : e ∈ A.border U) :
    ∃ x ∈ U, ∃ y ∈ Uᶜ, (e ∈ A.border V ↔ ¬ (x ∈ V ↔ y ∈ V)) := by
  rw [mem_border] at he ⊢
  by_cases ht : A.tail e ∈ U
  · exact ⟨_,ht,_,mem_compl.mpr (fun hh => he (iff_of_true ht hh)),Iff.rfl⟩
  have hh : A.head e ∈ U := by tauto
  exact ⟨_,hh,_,mem_compl.mpr ht,by tauto⟩

lemma DiskSide.minimal (h : A.DiskSide U) (hv : A.border V ⊆ A.border U)
    (he : e ∈ A.border V) : A.border U ⊆ A.border V := by
  intro f hf
  obtain ⟨x,hx,y,hy,hh⟩ := border_ends V (hv he)
  obtain ⟨z,hz,w,hw,hg⟩ := border_ends V hf
  have hc : A.border V ⊆ A.border Uᶜ := by rwa [border_compl]
  rw [hg,← h.mono hv x hx z hz,← h.compl.mono hc y hy w hw]
  exact hh.mp he

lemma DiskSide.nonempty (h : A.DiskSide U) (g : A.Connected) :
    (A.border U).Nonempty := by
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨y,hy⟩ := h.2.1
  exact nonempty_iff_ne_empty.mpr fun hn => mem_compl.mp hy ((not_sep hn g x y).mp hx)

omit [Fintype E] [DecidableEq Y] in
lemma LoopSet.limit (h : B.LoopSet S) (P : Y → Prop) [DecidablePred P]
    (hp : ∀ e ∈ S, P (B.tail e) ↔ P (B.head e)) :
    B.LoopSet (S.filter fun e => P (B.tail e)) := by
  intro p
  let q (a : Y) := if P a then p a else 0
  have he : ∑ e ∈ S.filter (fun e => P (B.tail e)), B.gradient p e =
      ∑ e ∈ S, B.gradient q e := by
    rw [sum_filter]
    refine sum_congr rfl fun e he => ?_
    by_cases hn : P (B.tail e)
    · simp [q,gradient,hn,(hp e he).mp hn]
    simp [q,gradient,hn,mt (hp e he).mpr hn]
  rw [he]
  exact h q

omit [DecidableEq Y] in
lemma DiskSide.clumped [Fintype Y] [Nonempty X] [Nonempty Y] [DecidableEq E]
    (h : A.DiskSide U) (g : A.Dual B) : B.Clumped (A.border U) := by
  classical
  intro a ha b hb P hp
  obtain ⟨e,he,ha⟩ := ha
  obtain ⟨f,hf,hb⟩ := hb
  obtain ⟨V,hv⟩ := g.border ((g.even U).limit P hp)
  have hc : A.border V ⊆ A.border U := by rw [hv]; exact filter_subset _ _
  have hx (x : Y) (i : E) (hi : i ∈ A.border U) (hx : B.Touch x i) :
      P x ↔ i ∈ A.border V := by
    rw [hv,mem_filter,and_iff_right hi]
    rcases hx with rfl|rfl
    · rfl
    exact (hp _ hi).symm
  rw [hx a e he ha,hx b f hf hb]
  exact ⟨fun h₁ => h.minimal hc h₁ hf,fun h₂ => h.minimal hc h₂ he⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialTrial
section
/-!
# Trials for the bounded list of pins

The data to enumerate are a start spoke, a band shift, crossing
spokes, bottom roots, and one site per marked class. The choice of
decreasing edges for the breadth-first forest is a parameter.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq E] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype X] [Fintype Y] {h c : ℕ}
structure Trial (E X Y : Type*) where
  start : E
  shift : ℕ
  cross : Finset E
  roots : Finset Y
  marks : List X

abbrev Pick (E Y : Type*) := Finset E → Finset Y → Y → E

def Picks (B : Arcs E Y) (p : Pick E Y) := ∀ F U, B.Points F U (p F U)

omit [Fintype E] [Fintype Y] [DecidableEq Y] in
lemma pick_exists [Nonempty E] (B : Arcs E Y) : ∃ p, B.Picks p := by
  choose p hp using fun F U => parents_exist B F U
  exact ⟨p,hp⟩

namespace Trial

variable {t : Trial E X Y} {p : Pick E Y}
    {G : Type*} {d : G → X} {P : Finset G}

structure Bounded (t : Trial E X Y) (h c : ℕ) : Prop where
  shift : t.shift < h
  cross : t.cross.card ≤ c
  roots : t.roots.card ≤ 3*c+1
  nonempty : t.marks ≠ []
  marks : t.marks.length ≤ guessBound (3*c+1) c

variable (t : Trial E X Y) (B : Arcs E Y)

noncomputable def dist := B.depth univ {B.tail t.start}

noncomputable def band (h : ℕ) := bands (t.dist B) h t.shift

noncomputable def edges (h : ℕ) := B.flat (t.band B h)

noncomputable def nodes (h : ℕ) := B.wave (t.edges B h) t.roots (3*h)

noncomputable def retained (h : ℕ) := B.retain (t.band B h) t.cross (t.nodes B h)

noncomputable def forest (p : Pick E Y) (h : ℕ) :=
  parents (p (t.edges B h) t.roots) (t.nodes B h) t.roots

open scoped Classical in
noncomputable def free (A : Arcs E X) (h : ℕ) :=
  univ.filter (fun x => ∀ z ∈ t.marks, ¬A.Linked (t.retained B h)ᶜ x z)

noncomputable def pins (A : Arcs E X) (h : ℕ) :=
  t.marks.map (A.piece (t.retained B h)ᶜ)

def Valid (A : Arcs E X) (p : Pick E Y) (h : ℕ) (d : G → X) (P : Finset G) :=
  B.Admissible (t.dist B) h t.shift t.roots t.cross (3*h) ∧
  A.PassTest B (t.retained B h) (t.forest B p h) (t.band B h) t.start (t.free B A h) ∧
  A.Light (t.forest B p h)ᶜ (t.free B A h) d P

variable (A : Arcs E X)

lemma marks_free (h : ℕ) :
    A.Unpinned (t.retained B h)ᶜ t.marks.toFinset (t.free B A h) := by
  classical
  intro x
  simp [free]

omit [DecidableEq X] in
lemma pins_eq (h : ℕ) (Q : Finset X) :
    Q ∈ t.pins B A h ↔ ∃ z ∈ t.marks, A.piece (t.retained B h)ᶜ z = Q := by
  simp [pins]

variable {A B t}

lemma scaffold [Nonempty E] (g : B.Connected) (hp : B.Picks p) (hh : 0 < h)
    (ht : t.Valid B A p h d P) :
    B.Scaffold (t.retained B h) (t.forest B p h) (t.nodes B h) t.roots
      (t.band B h) (3*h) (B.tail t.start) := by
  obtain ⟨a,ha⟩ := g.road (B.tail t.start)
  exact ha.scaffold hh ht.1 (hp _ _)

lemma panels [Nonempty E] [Nonempty X] [Nonempty Y]
    (hd : A.Dual B) (hl : A.Local B) (hp : B.Picks p) (hh : 0 < h)
    (ht : t.Valid B A p h d P) :
    ∃ l, A.Panels B (t.forest B p h)ᶜ (t.free B A h) l (3*h) (2*(2*(3*h)+1)) :=
  ht.2.1.panels (scaffold hd.right hp hh ht) (t.marks_free B A h) hd hl (Incident.tail _ _)

end Trial

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialExists
section
/-!
# A valid trial for each short disk

No optimization oracle enters this step. The parent function may use
any tie rule. The marks include a site outside the target side to fix
the orientation of its assignment.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq E] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype X] [Fintype Y] {h c : ℕ}
variable {G : Type*} {p : Pick E Y}
theorem DiskSide.trial [Nonempty E] [Nonempty X] [Nonempty Y]
    (hd : A.DiskSide U) (g : A.Dual B) (hp : B.Picks p)
    (hh : 0 < h) (hs : (A.border U).card ≤ h*c)
    (d : G → X) (P : Finset G) :
    ∃ t : Trial E X Y, t.Bounded h c ∧ t.Valid B A p h d P ∧
      A.border U ⊆ t.retained B h ∧ ∃ x ∈ t.marks, x ∉ U := by
  obtain ⟨x,hx⟩ := hd.2.1
  obtain ⟨f,hf⟩ := hd.nonempty g.left
  let w := B.tail f
  obtain ⟨a,ha⟩ := g.right.road w
  obtain ⟨q,C,N,hq,hc,hn,hv,hr⟩ :=
    ha.cover hh (Active.tail B hf) (hd.clumped g) hs
  let k := bands (B.depth univ {w}) h q
  let M := B.wave (B.flat k) N (3*h)
  let H := B.retain k C M
  have ht := ha.scaffold hh hv (hp _ _)
  have hc' : (B.crossings H k).card ≤ c := (card_le_card (B.retain_cross k C M)).trans hc
  obtain ⟨Z,hz,hl,hg⟩ := ht.marks g x f d P hn hc'
  let t : Trial E X Y := ⟨f,q,C,N,Z.toList⟩
  have hm : x ∈ t.marks := by simpa [t] using hz
  have hn' : t.marks ≠ [] := List.ne_nil_of_mem hm
  have hb : t.Bounded h c := ⟨hq,hc,hn,hn',by simpa [t] using hl⟩
  refine ⟨t,hb,⟨hv,?_⟩,hr,x,hm,mem_compl.mp hx⟩
  apply hg (t.free B A h)
  have hfree := t.marks_free B A h
  rw [show t.marks.toFinset = Z by simp [t]] at hfree
  exact hfree

lemma Trial.covers {t : Trial E X Y} (hc : A.border U ⊆ t.retained B h)
    (hx : ∃ x ∈ t.marks, x ∉ U) :
    (∀ Q ∈ t.pins B A h, Q ⊆ U ∨ Disjoint Q U) ∧ (∃ Q ∈ t.pins B A h, ¬Q ⊆ U) := by
  constructor
  · intro Q hQ
    obtain ⟨z,_,rfl⟩ := (t.pins_eq _ _ _ _).mp hQ
    exact piece_whole (disjoint_left.mpr fun _ he hh => mem_compl.mp hh (hc he)) z
  obtain ⟨x,hx,hn⟩ := hx
  exact ⟨_,(t.pins_eq _ _ _ _).mpr ⟨x,hx,rfl⟩,fun hh => hn (hh (mem_own _ _ _))⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialDisplay
section
/-!
# Connectivity of site classes and of disk shores

An edge-indexed presentation of a graph may repeat the same
adjacency. The zone predicate captures connectivity on a nonempty
induced subgraph of this presentation.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] {G : SimpleGraph X}
def Displays (A : Arcs E X) (G : SimpleGraph X) :=
  ∀ x y, G.Adj x y ↔ ∃ e, A.Step e x y

lemma Displays.zone (g : A.Displays G)
    (hu : (G.induce (U : Set X)).Connected) : A.Zone univ U := by
  intro P hp x hx y hy
  let V := (U : Set X)
  refine Demand.reach_iff (fun z : V => P z.1) ?_ (hu.preconnected ⟨x,hx⟩ ⟨y,hy⟩)
  intro a b hab
  obtain ⟨e,he⟩ := (g a b).mp hab
  have ha := a.property
  have hb := b.property
  change a.val ∈ U at ha
  change b.val ∈ U at hb
  rcases he with ⟨ht,hh⟩|⟨ht,hh⟩
  · have h := hp e (mem_univ _) (ht.symm ▸ ha) (hh.symm ▸ hb)
    rwa [ht,hh] at h
  have h := hp e (mem_univ _) (ht.symm ▸ hb) (hh.symm ▸ ha)
  rw [ht,hh] at h
  exact h.symm

omit [Fintype E] in
lemma Displays.connect (g : A.Displays G) (hz : A.Zone F U) (hn : U.Nonempty) :
    (G.induce (U : Set X)).Connected := by
  let H := G.induce (U : Set X)
  obtain ⟨x,hx⟩ := hn
  refine {preconnected := ?_, nonempty := ⟨⟨x,hx⟩⟩}
  intro a b
  let P (t : X) := ∃ ht : t ∈ U, H.Reachable a ⟨t,ht⟩
  have hh (e : E) (_ : e ∈ F) (ht : A.tail e ∈ U) (hh : A.head e ∈ U) :
      P (A.tail e) ↔ P (A.head e) := by
    have hg : H.Adj ⟨_,ht⟩ ⟨_,hh⟩ := (g _ _).mpr ⟨e,.inl ⟨rfl,rfl⟩⟩
    exact ⟨fun ⟨_,he⟩ => ⟨hh,he.trans hg.reachable⟩,fun ⟨_,he⟩ => ⟨ht,he.trans hg.symm.reachable⟩⟩
  obtain ⟨_,hc⟩ := (hz P hh a a.property b b.property).mp ⟨a.property,.refl _⟩
  exact hc

variable [Fintype X]

lemma Displays.disk [DecidableEq X] (g : A.Displays G)
    (hu : (G.induce (U : Set X)).Connected)
    (hv : (G.induce (Uᶜ : Finset X)).Connected) : A.DiskSide U := by
  obtain ⟨x⟩ := hu.nonempty
  obtain ⟨y⟩ := hv.nonempty
  exact ⟨⟨x,x.property⟩,⟨y,y.property⟩,g.zone hu,g.zone hv⟩

omit [Fintype E] in
lemma Displays.pin (g : A.Displays G) (F : Finset E) (x : X) :
    (G.induce (A.piece F x : Set X)).Connected :=
  g.connect (zone_piece _ _ _) ⟨x,mem_own _ _ _⟩

lemma Displays.full [Nonempty X] (g : A.Displays G) (hc : A.Connected) :
    (G.induce ((univ : Finset X) : Set X)).Connected :=
  g.connect (F := univ) (fun P hp x _ y _ => hc.linked x y P
    (fun e he => hp e he (mem_univ _) (mem_univ _))) univ_nonempty

end Planar.Tree.Radial.Arcs
end

-- Planar.TreePartition
section
/-!
# Listing the retained assignments

Each partition is a list of connected pins. A sublist specifies which
ones have bit one. The list of rows is computed by one constrained
minimum-cut test per sublist, independently of the size of the free set.
Choosing the first pin orients each pair of complementary assignments.
-/

namespace Planar.Tree.Medial

structure Row (α : Type*) where
  parts : List (Finset α)
  bits : Finset (Finset α)
  deriving DecidableEq

namespace Row

variable {α : Type*} [DecidableEq α] {p : List (Finset α)} {r : Row α}
    {L : List (List (Finset α))} {X Y : Finset α} {b u : ℕ}

def free [Fintype α] (p : List (Finset α)) : Finset α := (joinMasks p)ᶜ

def flip (r : Row α) : Row α := ⟨r.parts, r.parts.toFinset \ r.bits⟩

def ones (r : Row α) : List (Finset α) :=
  r.parts.filter (fun X => decide (X ∈ r.bits))

def lower (r : Row α) : Finset α := joinMasks r.ones

def upper [Fintype α] (r : Row α) : Finset α := r.flip.lowerᶜ

def first (r : Row α) : Bool := decide (r.parts.headD ∅ ∈ r.bits)

def select (p : List (Finset α)) (X : Finset α) : Row α :=
  ⟨p, p.toFinset.filter (· ⊆ X)⟩

def assignments (L : List (List (Finset α))) : List (Row α) :=
  L.flatMap (fun p => p.sublists.map (fun q => ⟨p, q.toFinset⟩))

lemma assignments_length (hb : ∀ p ∈ L, p.length ≤ b) :
    (assignments L).length ≤ L.length * 2 ^ b := by
  induction L with
  | nil => simp [assignments]
  | cons p L ih =>
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (hb _ List.mem_cons_self)
    have hl := ih (fun q hq => hb _ (List.mem_cons_of_mem _ hq))
    change ((_ : List (Row α)) ++ assignments L).length ≤ _
    rw [List.length_append, List.length_map, List.length_sublists, List.length_cons,
      Nat.add_mul, one_mul]
    omega

lemma mem_assignments : r ∈ assignments L ↔ r.parts ∈ L ∧ r.bits ⊆ r.parts.toFinset := by
  constructor
  · intro h
    obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    refine ⟨hq, ?_⟩
    intro X hx
    exact List.mem_toFinset.mpr ((List.mem_sublists.mp hl).subset (List.mem_toFinset.mp hx))
  · rintro ⟨hp, hb⟩
    let l := r.parts.filter (fun X => decide (X ∈ r.bits))
    have hl : l.toFinset = r.bits := by
      ext X
      simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (hb h), h⟩⟩
    refine List.mem_flatMap.mpr ⟨_, hp, List.mem_map.mpr ⟨l,
      List.mem_sublists.mpr List.filter_sublist, ?_⟩⟩
    rw [hl]

lemma flip_flip (h : r.bits ⊆ r.parts.toFinset) : r.flip.flip = r := by
  have he : r.parts.toFinset \ (r.parts.toFinset \ r.bits) = r.bits := by
    ext X
    simp only [Finset.mem_sdiff]
    exact ⟨fun ⟨hp, hn⟩ => by_contra (fun he => hn ⟨hp, he⟩),
      fun hx => ⟨h hx, fun hn => hn.2 hx⟩⟩
  simp [flip, he]

lemma first_flip (h : r.parts ≠ []) : r.flip.first = !r.first := by
  have hh : r.parts.headD ∅ ∈ r.parts := by
    cases he : r.parts with
    | nil => contradiction
    | cons => simp
  simp at hh
  simp [first, flip, hh]

lemma mem_ones : X ∈ r.ones ↔ X ∈ r.parts ∧ X ∈ r.bits := by simp [ones]

lemma mem_zeros : X ∈ r.flip.ones ↔ X ∈ r.parts ∧ X ∉ r.bits := by
  simp [mem_ones, flip]

lemma mem_lower {a : α} : a ∈ r.lower ↔ ∃ X ∈ r.parts, X ∈ r.bits ∧ a ∈ X := by
  simp only [lower, mem_joinMasks, mem_ones]
  exact ⟨fun ⟨x, ⟨hp, hb⟩, ha⟩ => ⟨x, hp, hb, ha⟩,
    fun ⟨x, hp, hb, ha⟩ => ⟨x, ⟨hp, hb⟩, ha⟩⟩

lemma mem_flip_lower {a : α} : a ∈ r.flip.lower ↔ ∃ X ∈ r.parts, X ∉ r.bits ∧ a ∈ X := by
  simp only [lower, mem_joinMasks, mem_zeros]
  exact ⟨fun ⟨x, ⟨hp, hb⟩, ha⟩ => ⟨x, hp, hb, ha⟩,
    fun ⟨x, hp, hb, ha⟩ => ⟨x, ⟨hp, hb⟩, ha⟩⟩

lemma select_lower (p : List (Finset α)) (X : Finset α) : (select p X).lower ⊆ X := by
  intro a ha
  obtain ⟨U, _, hb, hu⟩ := mem_lower.mp ha
  exact (Finset.mem_filter.mp hb).2 hu

variable [Fintype α]

lemma select_upper (h : ∀ U ∈ p, U ⊆ X ∨ Disjoint U X) : X ⊆ (select p X).upper := by
  intro a ha
  apply Finset.mem_compl.mpr
  intro hz
  obtain ⟨U, hu, hb, hx⟩ := mem_flip_lower.mp hz
  rcases h U hu with hi | hd
  · exact hb (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu, hi⟩)
  · exact Finset.disjoint_left.mp hd hx ha

lemma select_proper (h : ∃ U ∈ p, ¬U ⊆ X) : (select p X).upper ≠ Finset.univ := by
  obtain ⟨U, hu, hs⟩ := h
  obtain ⟨a, ha, _⟩ := Finset.not_subset.mp hs
  intro he
  have hm : a ∈ (select p X).upper := he.symm ▸ Finset.mem_univ _
  exact Finset.mem_compl.mp hm (mem_flip_lower.mpr ⟨U, hu,
    fun hb => hs (Finset.mem_filter.mp hb).2, ha⟩)

lemma diff (r : Row α) : r.upper \ r.lower = free r.parts := by
  ext a
  simp only [upper, free, Finset.mem_sdiff, Finset.mem_compl, mem_flip_lower, mem_joinMasks]
  simp only [mem_lower]
  constructor
  · rintro ⟨hz, ho⟩ ⟨U, hu, ha⟩
    by_cases h : U ∈ r.bits
    · exact ho ⟨U, hu, h, ha⟩
    · exact hz ⟨U, hu, h, ha⟩
  · intro h
    exact ⟨fun ⟨U, hu, _, ha⟩ => h ⟨U, hu, ha⟩,
      fun ⟨U, hu, _, ha⟩ => h ⟨U, hu, ha⟩⟩

lemma flip_upper (h : r.bits ⊆ r.parts.toFinset) : r.flip.upper = r.lowerᶜ := by
  rw [upper, flip_flip h]

lemma flip_lower (r : Row α) : r.flip.lower = r.upperᶜ := by simp [upper]

variable {cost : Finset α → Finset α → ℕ} {ord : Finset α → ℕ}

def retained (L : List (List (Finset α))) (cost : Finset α → Finset α → ℕ) (u : ℕ) :
    List (Row α) :=
  (assignments L).filter (fun r => decide (cost r.lower r.upper ≤ u))

lemma retained_length (hb : ∀ p ∈ L, p.length ≤ b) :
    (retained L cost u).length ≤ L.length * 2 ^ b :=
  (List.length_filter_le _ _).trans (assignments_length hb)

lemma mem_retained (hc : CoverTest.Cuts ord u cost) :
    r ∈ retained L cost u ↔ r.parts ∈ L ∧ r.bits ⊆ r.parts.toFinset ∧
      ∃ X, r.lower ⊆ X ∧ X ⊆ r.upper ∧ ord X ≤ u := by
  simp only [retained, List.mem_filter, mem_assignments, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨hp, hb, hl⟩
    obtain ⟨X, hx, hu, ho⟩ := hc.witness _ _ hl
    exact ⟨hp, hb, X, hx, hu, ho.trans hl⟩
  · rintro ⟨hp, hb, X, hx, hu, ho⟩
    exact ⟨hp, hb, (hc.lower _ _ _ hx hu).trans ho⟩

lemma select_mem (hc : CoverTest.Cuts ord u cost) (hp : p ∈ L)
    (hl : ord X ≤ u) (h : ∀ U ∈ p, U ⊆ X ∨ Disjoint U X) :
    select p X ∈ retained L cost u :=
  (mem_retained hc).mpr ⟨hp, Finset.filter_subset _ _, X, select_lower _ _, select_upper h, hl⟩

lemma flip_mem (hc : CoverTest.Cuts ord u cost) (hs : ∀ X, ord Xᶜ = ord X)
    (h : r ∈ retained L cost u) : r.flip ∈ retained L cost u := by
  obtain ⟨hp, hb, X, hx, hu, ho⟩ := (mem_retained hc).mp h
  refine (mem_retained hc).mpr ⟨hp, Finset.sdiff_subset, Xᶜ, ?_, ?_, by rwa [hs]⟩
  · rw [flip_lower]
    exact compl_le_compl hu
  · rw [flip_upper hb]
    exact compl_le_compl hx

end Row
end Planar.Tree.Medial
end

-- Planar.SweepGroupPack
section
/-!
# Small additions at direct sets

The witnesses for different exceptional members of a disjoint family
are themselves disjoint. A small witness precludes all others, and
without a small witness the doubled cut of the base pays for at most
three of them.
-/

namespace Planar.Sweep

open Finset Demand

variable {α ι : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {masks : Finset α → Prop} {c Λ : ℤ}
  {A B P : Finset α} {w : α → ℕ}
  {s : Finset ι} {f : ι → Finset α}

theorem MinimalGroup.additions_le_three (h : MinimalGroup es ds masks c A B)
    (hc : Connects es) (hd : ∀ d ∈ ds, Spans es d.1)
    (ho : OrderRule es ds c Λ) (hp : Priority es ds)
    (ha : Attachment es ds masks c Λ) (hs : SmallDirect es ds masks c Λ w)
    (hadd : ∀ i ∈ s, Addition es ds A B (f i))
    (hpair : (s : Set ι).PairwiseDisjoint f) : s.card ≤ 3 := by
  by_cases hh : ∃ i ∈ s, cutSize es (f i) ≤ Λ
  · obtain ⟨i,hi,hl⟩ := hh
    have hu : ∀ j ∈ s, i = j := by
      intro j hj
      by_contra hn
      exact h.unique_of_small hc hd ha hs (hadd i hi) hl (hadd j hj) (hpair hi hj hn)
    have h₁ : s.card ≤ 1 := card_le_one.mpr
      (fun a ha b hb => (hu a ha).symm.trans (hu b hb))
    omega
  · have hb := (ho B).mp h.direct.1
    have hll := cutSize_nonneg es B
    apply card_le_three_of_sum (b := Λ + 1) (g := fun i => cutSize es (f i)) (by omega)
    · intro i hi
      have hlt : Λ < cutSize es (f i) := lt_of_not_ge (fun h => hh ⟨i,hi,h⟩)
      omega
    · have hsum := cutSize_pack (fun i hi => (hadd i hi).disjoint)
        hpair (fun i hi => hp (hadd i hi).cost_le)
      omega

/-- At most three sets from the disjoint family can contain a
nonempty subset whose addition does not raise the refined price. -/
theorem MinimalGroup.group_pack (h : MinimalGroup es ds masks c A B)
    (hc : Connects es) (hd : ∀ d ∈ ds, Spans es d.1)
    (ho : OrderRule es ds c Λ) (hp : Priority es ds)
    (ha : Attachment es ds masks c Λ) (hs : SmallDirect es ds masks c Λ w)
    (hfree : ∀ i ∈ s, f i ⊆ A \ B) (hpair : (s : Set ι).PairwiseDisjoint f) :
    ∃ t ⊆ s, t.card ≤ 3 ∧ ∀ i ∈ s, i ∉ t → ∀ ⦃Y⦄, Y.Nonempty → Y ⊆ f i →
      (refined ds es (Permitted es ds masks c A)).price B <
        (refined ds es (Permitted es ds masks c A)).price (B ∪ Y) := by
  classical
  let t := s.filter (fun i => ∃ X, X ⊆ f i ∧ Addition es ds A B X)
  have he : ∀ i ∈ t, ∃ X, X ⊆ f i ∧ Addition es ds A B X :=
    fun _ hi => (mem_filter.mp hi).2
  let g : ι → Finset α := fun i => if hi : i ∈ t then (he i hi).choose else ∅
  have hg : ∀ i ∈ t, g i ⊆ f i ∧ Addition es ds A B (g i) := by
    intro i hi
    simp [g,hi]
    exact (he i hi).choose_spec
  have ht : t ⊆ s := filter_subset ..
  have hpair' : (t : Set ι).PairwiseDisjoint g :=
    fun i hi j hj h => (hpair (ht hi) (ht hj) h).mono (hg i hi).1 (hg j hj).1
  refine ⟨t,ht,h.additions_le_three hc hd ho hp ha hs (fun i hi => (hg i hi).2) hpair',?_⟩
  intro i hi hn Y hy hsub
  by_contra! hle
  exact hn (mem_filter.mpr ⟨hi,Y,hsub,hy,hsub.trans (hfree i hi),hle⟩)

end Planar.Sweep
end
