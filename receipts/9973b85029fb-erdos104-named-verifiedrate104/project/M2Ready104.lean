import M2Rate104
import M2Seats104
import M1Sharp104
import Mathlib.Tactic.Choose

/-!
# End-to-end finite extraction (draft, not a claimed proof of Budget or
Replacement). The generic-model step is explicit and confined to
Replacement. All postselection data are taken from that same model.
-/
namespace Erdos104.M2
open Finset UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

abbrev Coords104 := ℕ→Pt ℂ
abbrev Ctr104 := Row ℕ→Pt ℂ

structure RealTable (W : Finset ℕ) (K : Finset (Row ℕ)) (X : Coords104) (C : Ctr104) : Prop where
  physical : A0.Physical K supp W X C
  shape : M1.Shape K supp X
  rv : ∀ i∈W,(X i).2=Star.star (X i).1
  re : ∀ e∈K,(C e).2=Star.star (C e).1

variable {q : Key} {X : Coords104} {C : Ctr104}

theorem RealTable.restrict {W U : Finset ℕ} {K A : Finset (Row ℕ)}
    (r : RealTable W K X C) (uw : U ⊆ W) (ak : A ⊆ K) : RealTable U A X C where
  physical := ⟨fun _ h _ k e => r.physical.vertices (uw h) (uw k) e,
    fun _ h _ k e => r.physical.centers (ak h) (ak k) e,
    fun t ht => r.physical.hit t (ak ht)⟩
  shape := fun e he => r.shape e (ak he)
  rv := fun i hi => r.rv i (uw hi)
  re := fun e he => r.re e (ak he)

theorem RealTable.backing (r : RealTable (points q) (edges q) X C)
    (h : Proper q) : Backing q Triple X C where
  vertices := fun _ _ i j eq =>
    r.physical.vertices (Finset.mem_range.mpr i) (Finset.mem_range.mpr j) eq
  centers := fun _ i _ j eq => r.physical.centers (mem_edges.mpr i) (mem_edges.mpr j) eq
  rows := by
    intro e he
    have k : e ∈ edges q := mem_edges.mpr he
    have gr := ground h e k
    have hit := r.physical.hit e k
    have a := (mem_supp e e.1).mpr (.inl rfl)
    have b := (mem_supp e e.2.1).mpr (.inr (.inl rfl))
    have d := (mem_supp e e.2.2).mpr (.inr (.inr rfl))
    obtain ⟨c,tag⟩ := h.tags
    obtain ⟨i,j,l⟩ := distinct (tag e he)
    exact ⟨hit _ a,hit _ b,hit _ d,
      fun eq => i (r.physical.vertices (gr a) (gr b) eq),
      fun eq => j (r.physical.vertices (gr b) (gr d) eq),
      fun eq => l (r.physical.vertices (gr a) (gr d) eq)⟩

theorem ordered_shape (q : Key) (X : Coords104)
    (h : ∀ e∈q.2, AlgebraicIndependent ℚ
      ![A0.chord (X e.1) (X e.2.1), A0.chord (X e.1) (X e.2.2)]) :
    M1.Shape (edges q) supp X := by
  intro e he
  have a := (mem_supp e e.1).mpr (.inl rfl)
  exact ⟨e.1,a,e.2.1,(mem_supp _ _).mpr (.inr (.inl rfl)),
    e.1,a,e.2.2,(mem_supp _ _).mpr (.inr (.inr rfl)),h e (mem_edges.mp he)⟩

def Replacement (T : Tests104) :=
  ∀ q : Key, Proper q → 0<q.1 → 0<q.2.length →
    (∀ j : ℕ, Realized q (accept T j)) →
      ∃ X C, RealTable (points q) (edges q) X C

/-- The finite family quantifiers precede the choice of the analytic
witness. In particular the same X,C are used for all retained edges. -/
theorem prefix_family (bad : ¬ Extract.target) (T : Tests104) (loss : Budget T)
    (mono : ∀ k l, k≤l → ∀ x y z, T l x y z → T k x y z)
    (replace : Replacement T) :
    ∃ D : ℕ, 0<D ∧ ∃ q : ℕ→Key, ∃ c : ℕ→ℕ→Fin 3,
      ∃ X : ℕ → Coords104, ∃ C : ℕ → Ctr104, ∀ i,
        Compressed D i (q i) ∧ (∀ e∈edges (q i), Tags (c i) e) ∧
        RealTable (points (q i)) (edges (q i)) (X i) (C i) := by
  obtain ⟨D,hd,e⟩ := physical_patterns bad T loss mono
  have all (i : ℕ) : ∃ (a : Key) (c : ℕ→Fin 3) (x : Coords104) (y : Ctr104),
      Compressed D i a ∧ (∀ e∈edges a, Tags c e) ∧ RealTable (points a) (edges a) x y := by
    obtain ⟨u,p,models⟩ := e i
    have pos := Nat.lt_of_lt_of_le (Nat.succ_pos _) (p.large hd)
    have kp : 0 < span D i := Nat.mul_pos (Nat.mul_pos (by decide) hd) (Nat.succ_pos _)
    obtain ⟨x,y,r⟩ := replace u p.toProper pos (positive kp p.low) models
    obtain ⟨c,t⟩ := p.tags
    exact ⟨u,c,x,y,p,fun _ m => t _ (mem_edges.mp m),r⟩
  choose qs cs xs ys props using all
  exact ⟨D,hd,qs,cs,xs,ys,props⟩

structure Window (γ : ℝ) (W : Finset ℕ) (K : Finset (Row ℕ))
    (c : ℕ→Fin 3) (X : Coords104) (C : Ctr104) : Prop where
  design : A0.Design K supp W (γ/2)
  actual : RealTable W K X C
  tags : ∀ e∈K, Tags c e
  sharp : M1.sharp supp K X
  density : γ * (W.card : ℝ)^2/2 ≤ K.card

/-- δ = 1/(14688 D) is internal to select_fixed; the γ returned
here is M3's output and need not equal δ. Design uses γ/2. -/
theorem extract_windows (bad : ¬ Extract.target) (T : Tests104) (loss : Budget T)
    (mono : ∀ k l, k≤l → ∀ x y z, T l x y z → T k x y z)
    (replace : Replacement T) :
    ∃ γ : ℝ, 0<γ ∧ ∃ p : Fin 3, ∃ W : ℕ→Finset ℕ, ∃ K : ℕ→Finset (Row ℕ),
      ∃ c : ℕ→ℕ→Fin 3, ∃ X : ℕ → Coords104, ∃ C : ℕ → Ctr104,
      (∀ n : ℕ, γ*(n:ℝ)/2 ≤ (W n).card) ∧
      (∃ N : ℕ, ∀ n : ℕ, N≤n → Window γ (W n) (K n) (c n) (X n) (C n)) ∧
      (∀ r : Fin 3, r≠p → ∀ d : ℕ, ∀ ε : ℝ, 0<ε →
        ∃ N : ℕ, ∀ n : ℕ,N≤n → Anchor.Scarce (W n) (X n) (fun i => c n i=r) d ε) := by
  obtain ⟨D,hd,q,c,X,C,r⟩ := prefix_family bad T loss mono replace
  have h := fun i => (r i).1
  have t := fun i => (r i).2.1
  have z := fun i => (r i).2.2
  obtain ⟨γ,p,idx,W,K,_,s⟩ := physical_select hd h t
    (fun i => (z i).backing (h i).toProper)
    (fun i j u => (z i).rv j (Finset.mem_range.mpr u))
  refine ⟨γ,s.pos,p,W,K,c ∘ idx,X ∘ idx,C ∘ idx,
    fun n => (s.data n).2.2.2.1,?_,fun a ne d ε he => s.scarce a ne d ε he⟩
  obtain ⟨N,v⟩ := s.ready
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨l,u⟩ := v n hn
  obtain ⟨_,vs,es,_,den,_⟩ := s.data n
  have d := s.design h t n l u
  have a := (z (idx n)).restrict vs es
  exact ⟨d,a,fun e he => t _ _ (es he),a.shape.sharp a.physical d.three,den⟩

end
end Erdos104.M2
