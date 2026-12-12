
import Hobbs.Triangles

/-! Section A. Incidences of the triangle graph and edge weights. -/
open SimpleGraph
namespace Hobbs.Tri
universe u
variable {V : Type u} {G : SimpleGraph V}
variable {T U W : Tri G} {x y z w : V}

def Wire (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ Bare G x y

theorem Wire.symm (h : Wire G x y) : Wire G y x :=
  h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)

structure Connect (T U : Tri G) (x y : V) : Prop where
  ne : T ≠ U
  src : x ∈ T
  dst : y ∈ U
  wire : Wire G x y

theorem Connect.symm (h : Connect T U x y) : Connect U T y x :=
  ⟨h.ne.symm, h.dst, h.src, h.wire.symm⟩

/-- Given a corner and its incident triangle, there is a continuation. -/
theorem exists_connect [Fintype V] [DecidableRel G.Adj] (hd : ∀ v, 3 ≤ G.degree v)
    (hf : ClawFree G) (tx : x ∈ T) : ∃ U y, Connect T U x y := by
  obtain ⟨y, xy, ny⟩ := outside hd tx
  by_cases h : ∃ z, G.Adj x z ∧ G.Adj y z
  · obtain ⟨z, xz, yz⟩ := h
    obtain ⟨U, ux, uy, _⟩ := mk_three xy xz yz
    exact ⟨U, x, fun e => ny (e.symm ▸ uy), tx, ux, .inl rfl⟩
  · obtain ⟨U, uy⟩ := through hd hf y
    exact ⟨U, y, fun e => ny (e.symm ▸ uy), tx, uy, .inr ⟨xy, fun z a b => h ⟨z,a,b⟩⟩⟩

/-- Two continuations from one corner have identical destinations. -/
theorem Connect.functional (hf : ClawFree G) (h4 : NoFour G)
    (h : Connect T U x y) (k : Connect T W x z) : U = W ∧ y = z := by
  rcases h.wire with rfl | hy
  · rcases k.wire with rfl | hz
    · exact ⟨other_triangle_unique hf h4 h.src h.dst k.dst h.ne k.ne, rfl⟩
    · exact (h.ne (hz.equal hf h4 h.src h.dst)).elim
  · rcases k.wire with rfl | hz
    · exact (k.ne (hy.equal hf h4 k.src k.dst)).elim
    · have e := hy.only hf h4 h.src hz.1 (hz.out k.src)
      subst z
      exact ⟨hy.symm.equal hf h4 h.dst k.dst, rfl⟩

theorem Connect.bare_other (h : Connect T U x y) (k : Connect T U z w)
    (hy : Bare G x y) (ex : x ≠ z) (ey : y ≠ w) : Bare G z w := by
  rcases k.wire with rfl | e
  · exact (hy.2 z (adj h.src k.src ex) (adj h.dst k.dst ey)).elim
  · exact e

/-- Two distinct triangles are joined in at most one way. -/
theorem Connect.unique (hf : ClawFree G) (h4 : NoFour G)
    (h : Connect T U x y) (k : Connect T U z w) : x = z := by
  by_cases ex : x = z
  · exact ex
  by_cases ey : y = w
  · subst w
    exact (h.symm.functional hf h4 k.symm).2
  exfalso
  rcases h.wire with rfl | hy
  · rcases k.wire with rfl | hw
    · exact h.ne (eq_of_pair h4 h.src k.src h.dst k.dst ex)
    · exact hw.2 x (adj k.src h.src (Ne.symm ex)) (adj k.dst h.dst (Ne.symm ey))
  · have hw := h.bare_other k hy ex ey
    have e := h4 hy.1 (adj h.dst k.dst ey) hw.1.symm (adj k.src h.src (Ne.symm ex))
    rcases e with e | e
    · exact hy.symm.out h.dst (e.symm ▸ k.dst)
    · exact hy.out h.src (e.symm ▸ k.src)

def graph (G : SimpleGraph V) : SimpleGraph (Tri G) where
  Adj T U := ∃ x y, Connect T U x y
  symm := ⟨by rintro T U ⟨x,y,h⟩; exact ⟨y,x,h.symm⟩⟩
  loopless := ⟨by rintro T ⟨x,y,h⟩; exact h.ne rfl⟩

theorem Connect.adj (h : Connect T U x y) : (graph G).Adj T U := ⟨x, y, h⟩

theorem meeting (ne : T ≠ U) (tx : x ∈ T) (ux : x ∈ U) : Connect T U x x :=
  ⟨ne, tx, ux, .inl rfl⟩

open scoped Classical in
noncomputable def port (T U : Tri G) : V :=
  if h : ∃ x y, Connect T U x y then h.choose
  else (Finset.card_pos.mp (by simp [T.card] : 0 < T.val.card)).choose

theorem port_spec (a : (graph G).Adj T U) : ∃ y, Connect T U (port T U) y := by
  change ∃ x y, Connect T U x y at a
  rw [port, dif_pos a]
  exact a.choose_spec

theorem Connect.src_eq (hf : ClawFree G) (h4 : NoFour G) (h : Connect T U x y) :
    port T U = x := by
  obtain ⟨_, hp⟩ := port_spec h.adj
  exact hp.unique hf h4 h

theorem ports (hf : ClawFree G) (h4 : NoFour G) (a : (graph G).Adj T U) :
    Connect T U (port T U) (port U T) := by
  obtain ⟨y, h⟩ := port_spec a
  rw [h.symm.src_eq hf h4]
  exact h

theorem port_inj (hf : ClawFree G) (h4 : NoFour G)
    (a : (graph G).Adj T U) (b : (graph G).Adj T W) (e : port T U = port T W) :
    U = W := by
  obtain ⟨_, h⟩ := port_spec a
  obtain ⟨_, k⟩ := port_spec b
  rw [e] at h
  exact (h.functional hf h4 k).1

/-- A bijection, not just an upper degree bound. -/
theorem cubic [Fintype V] [DecidableRel G.Adj] [DecidableRel (graph G).Adj]
    (hd : ∀ v, 3 ≤ G.degree v) (hf : ClawFree G) (h4 : NoFour G) (T : Tri G) :
    (graph G).degree T = 3 := by
  rw [← card_neighborFinset_eq_degree, ← T.card]
  refine Finset.card_bij (fun U _ => port T U) ?_ ?_ ?_
  · intro U h
    exact (ports hf h4 (mem_neighborFinset .. |>.mp h)).src
  · intro U h W k e
    exact port_inj hf h4 (mem_neighborFinset .. |>.mp h) (mem_neighborFinset .. |>.mp k) e
  · intro x hx
    obtain ⟨U, _, h⟩ := exists_connect hd hf (show x ∈ T from hx)
    exact ⟨U, (mem_neighborFinset ..).mpr h.adj, h.src_eq hf h4⟩

open scoped Classical in
noncomputable def weight (T U : Tri G) : ℕ := if port T U = port U T then 1 else 2

theorem weight_symm (T U : Tri G) : weight T U = weight U T := by
  unfold weight
  rw [eq_comm (a := port T U)]
theorem weight_cases (T U : Tri G) : weight T U = 1 ∨ weight T U = 2 := by
  unfold weight
  split <;> simp

theorem weight_one : weight T U = 1 ↔ port T U = port U T := by
  unfold weight
  split <;> simp_all

theorem shared_iff (hf : ClawFree G) (h4 : NoFour G) (ne : T ≠ U) :
    (graph G).Adj T U ∧ weight T U = 1 ↔ ∃ x, x ∈ T ∧ x ∈ U := by
  constructor
  · rintro ⟨a, h⟩
    have c := ports hf h4 a
    exact ⟨_, c.src, weight_one.mp h |>.symm ▸ c.dst⟩
  · rintro ⟨x, tx, ux⟩
    have h := meeting ne tx ux
    exact ⟨h.adj, weight_one.mpr ((h.src_eq hf h4).trans (h.symm.src_eq hf h4).symm)⟩

end Hobbs.Tri
