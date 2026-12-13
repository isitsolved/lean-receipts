import M2Labels104
import Erdos104M3
import Fixed104
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# Ordered-pattern to M3 adapter (draft; requires a pinned Mathlib check)

Only one role convention is used up to M3: the original ordered slots.
The sparse-collision assumption is explicitly about the chosen model X.
This file does not move a curve bound between unrelated models.
-/
namespace Erdos104.M2
open Finset Erdos104Expander UnitCircleNetwork.Chords UnitCircleNetwork.T4
open scoped Classical
noncomputable section

variable {V : Type}

def supp [DecidableEq V] (e : Row V) : Finset V := {e.1,e.2.1,e.2.2}

theorem mem_supp [DecidableEq V] (e : Row V) (x : V) : x∈supp e ↔ Has e x := by
  simp only [supp, Finset.mem_insert, Finset.mem_singleton, Has]

theorem three [DecidableEq V] {e : Row V} {c : V→Fin 3}
    (h : Tags c e) : (supp e).card = 3 := by
  obtain ⟨a,b,d⟩ := distinct h
  have outer : e.1 ∉ ({e.2.1,e.2.2} : Finset V) := by simp [a,d]
  have inner : e.2.1 ∉ ({e.2.2} : Finset V) := by simp [b]
  unfold supp
  rw [Finset.card_insert_of_notMem outer, Finset.card_insert_of_notMem inner,
    Finset.card_singleton]

def points (q : Key) := Finset.range q.1
def edges (q : Key) := q.2.toFinset

theorem mem_edges {q : Key} {e : Row ℕ} : e∈edges q ↔ e∈q.2 := List.mem_toFinset

theorem ground {q : Key} (h : Proper q) (e : Row ℕ) (he : e∈edges q) :
    supp e ⊆ points q :=
  fun x hx => Finset.mem_range.mpr (h.ground _ (mem_edges.mp he) x ((mem_supp _ _).mp hx))

theorem pair_unique {q : Key} (h : Proper q)
    (e : Row ℕ) (he : e∈edges q) (f : Row ℕ) (hf : f∈edges q)
    (x y : ℕ) (ne : x≠y) (u : x∈supp e) (v : y∈supp e)
    (w : x∈supp f) (z : y∈supp f) : e=f := by
  obtain ⟨c,t⟩ := h.tags
  have a := mem_edges.mp he
  have b := mem_edges.mp hf
  exact unique h.lat (s:=e) (t:=f) a b (t _ a) (t _ b) ne
    ((mem_supp _ _).mp u) ((mem_supp _ _).mp v)
    ((mem_supp _ _).mp w) ((mem_supp _ _).mp z)

theorem quadratic {q : Key} (h : Proper q) (es : Finset (Row ℕ)) (sub : es ⊆ edges q)
    (W : Finset ℕ) : (internal es supp W).card ≤ W.card^2 := by
  let B := internal es supp W
  have hh := square_bound h.lat B.toList W.toList B.nodup_toList
  rw [Finset.length_toList,Finset.length_toList] at hh
  apply hh
  intro e he
  have r : e∈internal es supp W := Finset.mem_toList.mp he
  obtain ⟨a,b⟩ := Finset.mem_filter.mp r
  exact ⟨mem_edges.mp (sub a),
    Finset.mem_toList.mpr (b ((mem_supp _ _).mpr (.inl rfl))),
    Finset.mem_toList.mpr (b ((mem_supp _ _).mpr (.inr (.inl rfl))))⟩

def roleCurves (q : Key) (c : ℕ→Fin 3) (X : ℕ→Pt ℂ)
    (r : Fin 3) (d : ℕ) : Set (Finset ℕ) :=
  fun A => ∃ f : Pt ℂ→ℂ, Plane d f ∧ (∃ z, f z ≠ 0) ∧
    A = (points q).filter (fun i => c i=r ∧ f (X i)=0)

theorem role_once {q : Key} {c : ℕ→Fin 3} {X : ℕ→Pt ℂ}
    (t : ∀e∈edges q,Tags c e) (r : Fin 3) (d : ℕ) (A : Finset ℕ)
    (h : A ∈ roleCurves q c X r d) (e : Row ℕ) (he : e∈edges q) :
    (supp e ∩ A).card ≤ 1 := by
  obtain ⟨f,_,_,rfl⟩ := h
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨u,v⟩ := Finset.mem_inter.mp hi
  obtain ⟨x,y⟩ := Finset.mem_inter.mp hj
  exact one_per_role (t _ he) ((mem_supp _ _).mp u) ((mem_supp _ _).mp x)
    ((Finset.mem_filter.mp v).2.1.trans (Finset.mem_filter.mp y).2.1.symm)

def TwoSparse (q : ℕ→Key) (c : ℕ→ℕ→Fin 3) (X : ℕ→ℕ→Pt ℂ) :=
  ∀ r s : Fin 3, r ≠ s → ∀ d k : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ i : ℕ, N ≤ (points (q i)).card →
      ∀ A : Finset ℕ, A ∈ roleCurves (q i) (c i) (X i) r d →
      ∀ B : Finset ℕ, B ∈ roleCurves (q i) (c i) (X i) s k →
        (((bearing (edges (q i)) supp (points (q i)) A) ∩
            (bearing (edges (q i)) supp (points (q i)) B)).card : ℝ)
          ≤ ε * ((points (q i)).card : ℝ)^2

/-- Prop-level output mirrors Erdos104Expander.m3. idx is NOT by itself
monotone; apply Selected.increasing and carry W,K along the same map. -/
structure Selected (q : ℕ→Key) (c : ℕ→ℕ→Fin 3) (X : ℕ→ℕ→Pt ℂ)
    (γ : ℝ) (p : Fin 3) (idx : ℕ→ℕ) (W : ℕ→Finset ℕ) (K : ℕ→Finset (Row ℕ)) : Prop where
  pos : 0 < γ
  data : ∀ n, n ≤ (points (q (idx n))).card ∧ W n ⊆ points (q (idx n)) ∧
    K n ⊆ edges (q (idx n)) ∧ γ*(n : ℝ)/2 ≤ (W n).card ∧
    γ*((W n).card : ℝ)^2/2 ≤ (K n).card ∧
    (∀ e ∈ K n, supp e ⊆ W n) ∧
    (∀ v ∈ W n, γ * (((W n).erase v).card : ℝ) ≤ degree (K n) supp (W n) v) ∧
    (∀ U Z : Finset ℕ, Disjoint U Z → U ∪ Z = W n → U.card ≤ Z.card →
      γ * (W n).card * U.card ≤ (graphCut (K n) supp U Z).card)
  sparse : ∀ r : Fin 3, r ≠ p → ∀ d : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ A : Finset ℕ,
      A ∈ roleCurves (q (idx n)) (c (idx n)) (X (idx n)) r d →
        (((W n) ∩ A).card : ℝ) ≤ ε * (W n).card

variable {D : ℕ} {q : ℕ→Key} {c : ℕ→ℕ→Fin 3} {X : ℕ→ℕ→Pt ℂ}
    {γ : ℝ} {p : Fin 3} {idx : ℕ→ℕ} {W : ℕ→Finset ℕ} {K : ℕ→Finset (Row ℕ)}

theorem select_fixed (hd : 0<D) (h : ∀ i, Compressed D i (q i))
    (tags : ∀ i, ∀e∈edges (q i), Tags (c i) e) (sparse : TwoSparse q c X) :
    ∃ γ p idx W K, Selected q c X γ p idx W K := by
  have hp : 0 < ((14688*D : ℕ) : ℝ) := by positivity
  let δ : ℝ := 1 / ((14688*D : ℕ) : ℝ)
  have dense : ∀ n : ℕ, ∃ i : ℕ, n+1 ≤ (points (q i)).card ∧
      δ * ((points (q i)).card : ℝ)^2 ≤ (edges (q i)).card := by
    intro n
    refine ⟨n,?_,?_⟩
    · simpa only [points,Finset.card_range] using (h n).large hd
    · unfold δ
      rw [div_mul_eq_mul_div₀, one_mul, div_le_iff₀ hp,
        mul_comm ((edges (q n)).card : ℝ)]
      simp only [points,edges,Finset.card_range,List.toFinset_card_of_nodup (h n).nd]
      exact_mod_cast (h n).dense
  obtain ⟨g,hg,r,j,U,A,data,sp⟩ := Erdos104Expander.m3
    (fun i => points (q i)) (fun i => edges (q i)) (fun _ => supp)
    (fun i => roleCurves (q i) (c i) (X i))
    (fun i => ground (h i).toProper) (fun i e he => three (tags i e he))
    (fun i => pair_unique (h i).toProper) (fun i => quadratic (h i).toProper)
    (fun i => role_once (tags i)) δ (div_pos one_pos hp) dense sparse
  exact ⟨g,r,j,U,A,hg,data,sp⟩

theorem Selected.increasing (h : ∀ i, Compressed D i (q i))
    (z : Selected q c X γ p idx W K) :
    ∃ f : ℕ→ℕ, (∀ n,n≤f n) ∧ (∀ n,f n < f (n+1)) ∧
      (∀ n, idx (f n) < idx (f (n+1))) ∧
      Selected q c X γ p (idx ∘ f) (W ∘ f) (K ∘ f) := by
  obtain ⟨f,up,inc,step⟩ := chosen_idx q h idx
    (fun n => by simpa only [points,Finset.card_range] using (z.data n).1)
  refine ⟨f,up,inc,step,z.pos,?_,?_⟩
  · intro n
    obtain ⟨n0,n1,n2,n3,r⟩ := z.data (f n)
    have hγ := mul_le_mul_of_nonneg_left
      (show (n:ℝ) ≤ (f n:ℝ) by exact_mod_cast (up n)) z.pos.le
    exact ⟨(up n).trans n0,n1,n2,(div_le_div_of_nonneg_right hγ (by norm_num : (0:ℝ) ≤ 2)).trans n3,r⟩
  · intro r ne d ε hp
    obtain ⟨N,t⟩ := z.sparse r ne d ε hp
    exact ⟨N,fun n hn => t (f n) (hn.trans (up n))⟩

end
end Erdos104.M2
