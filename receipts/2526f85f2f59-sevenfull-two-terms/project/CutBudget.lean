import DegreeGap
import CutPrices

/-! Disjoint charges for the low and high cuts when no edge can cross both. -/
noncomputable section
namespace Prizmic.Candidate

variable (G : Candidate)

def LS := (List.range G.n).filter fun v => decide (degree G.E v < G.R)
def HS := (List.range G.n).filter fun v => decide (G.R < degree G.E v)

theorem ls_mem {v : ℕ} (hv : v < G.n) : v ∈ G.LS ↔ degree G.E v < G.R := by
  simp [LS,hv]

theorem hs_mem {v : ℕ} (hv : v < G.n) : v ∈ G.HS ↔ G.R < degree G.E v := by
  simp [HS,hv]

theorem cuts_pos : 0 < boundary G.LS G.E ∧ 0 < boundary G.HS G.E := by
  obtain ⟨_,⟨x,hx,rfl⟩,hx'⟩ := G.has_low
  obtain ⟨_,⟨y,hy,rfl⟩,hy'⟩ := G.has_high
  have w := G.valid.2.2.2 x hx y hy
  constructor
  · apply Nat.pos_of_ne_zero
    intro h
    have hh := no_boundary_walk h w
    rw [G.ls_mem hx,G.ls_mem hy] at hh
    omega
  · apply Nat.pos_of_ne_zero
    intro h
    have hh := no_boundary_walk h w
    rw [G.hs_mem hx,G.hs_mem hy] at hh
    omega

private theorem even_volume (S : List ℕ) (h : ∀ v ∈ S, degree G.E v % 2 = 0) :
    volume S G.E % 2 = 0 := by
  induction S with
  | nil => rfl
  | cons v S ih =>
    specialize ih (fun x hx => h x (by simp [hx]))
    change (degree G.E v + volume S G.E)%2 = 0
    rw [Nat.add_mod,h v (by simp),ih]

theorem even_low_inside (h : ∀ d, G.has d → d < G.R → d%2 = 0) :
    2 ≤ boundary G.LS G.E := by
  have hpar := boundary_parity (S:=G.LS) (List.Pairwise.filter _ List.nodup_range)
    G.valid.2.2.1
  have he : volume G.LS G.E%2 = 0 := by
    apply G.even_volume
    intro v hv
    have hx := List.mem_range.mp (List.mem_filter.mp hv).1
    exact h _ (G.occurs hx) ((G.ls_mem hx).mp hv)
  have := G.cuts_pos
  omega

theorem even_high_inside (h : ∀ d, G.has d → G.R < d → d%2 = 0) :
    2 ≤ boundary G.HS G.E := by
  have hpar := boundary_parity (S:=G.HS) (List.Pairwise.filter _ List.nodup_range)
    G.valid.2.2.1
  have he : volume G.HS G.E%2 = 0 := by
    apply G.even_volume
    intro v hv
    have hx := List.mem_range.mp (List.mem_filter.mp hv).1
    exact h _ (G.occurs hx) ((G.hs_mem hx).mp hv)
  have := G.cuts_pos
  omega

theorem even_low_outside (h : ∀ d, G.has d → G.R ≤ d → d%2 = 0) :
    2 ≤ boundary G.LS G.E := by
  let S := (List.range G.n).filter fun v => decide (G.R ≤ degree G.E v)
  have hpar := boundary_parity (S:=S) (List.Pairwise.filter _ List.nodup_range)
    G.valid.2.2.1
  have he : volume S G.E%2 = 0 := by
    apply G.even_volume
    intro v hv
    have hx := List.mem_range.mp (List.mem_filter.mp hv).1
    exact h _ (G.occurs hx) (of_decide_eq_true (List.mem_filter.mp hv).2)
  have heq : ∀ es : Edges, (∀ e ∈ es, e.1 < e.2 ∧ e.2 < G.n) →
      boundary G.LS es = boundary S es := by
    intro es
    induction es with
    | nil => exact fun _ => rfl
    | cons p es ih =>
      intro hm
      obtain ⟨x,y⟩ := p
      obtain ⟨hxy,hy⟩ : x < y ∧ y < G.n := hm (x,y) (by simp)
      have hx := Nat.lt_trans hxy hy
      specialize ih (fun e he => hm e (by simp [he]))
      rw [boundary,boundary,ih]
      have hx' : x ∈ S ↔ G.R ≤ degree G.E x := by simp [S,hx]
      have hy' : y ∈ S ↔ G.R ≤ degree G.E y := by simp [S,hy]
      simp only [G.ls_mem hx,G.ls_mem hy,hx',hy']
      split_ifs <;> omega
  have := G.cuts_pos
  specialize heq G.E G.valid.2.2.1
  omega

private theorem cut_edge {u v : ℝ}
    (hn : ¬G.has (G.R-1) ∨ ¬G.has (G.R+1))
    (hl : ∀ a, G.has a → a < G.R → u ≤ cost G.R a G.R)
    (hh : ∀ b, G.has b → G.R < b → v ≤ cost G.R G.R b)
    {a b : ℕ} (ha : G.has a) (hb : G.has b) (hc : cost G.R a b ≤ 1) :
    ((if a<G.R ↔ b<G.R then 0 else 1 : ℕ):ℝ)*u +
      ((if G.R<a ↔ G.R<b then 0 else 1 : ℕ):ℝ)*v ≤ cost G.R a b := by
  have h₁ := G.size ha
  have h₂ := G.size hb
  have hp := cost_nonneg G.R (a:=a) (b:=b) (by omega) (by omega)
  have hs : ¬(a < G.R ∧ G.R < b) := by
    rintro ⟨h,ht⟩
    have hx := jump_bound G.large (by omega : 0<a) (by omega : 0<b) h hc
    rcases hn with hn|hn
    · exact hn (by rwa [show G.R-1=a by omega])
    · exact hn (by rwa [show G.R+1=b by omega])
  have ht : ¬(b < G.R ∧ G.R < a) := by
    rintro ⟨h,ht⟩
    rw [cost_symm] at hc
    have hx := jump_bound G.large (by omega : 0<b) (by omega : 0<a) h hc
    rcases hn with hn|hn
    · exact hn (by rwa [show G.R-1=b by omega])
    · exact hn (by rwa [show G.R+1=a by omega])
  have hlow : ¬(a<G.R ↔ b<G.R) → u ≤ cost G.R a b := by
    intro h
    by_cases he : b=G.R
    · subst b; exact hl _ ha (by omega)
    have h' : a=G.R := by omega
    subst a; rw [cost_symm]; exact hl _ hb (by omega)
  have hhigh : ¬(G.R<a ↔ G.R<b) → v ≤ cost G.R a b := by
    intro h
    by_cases he : a=G.R
    · subst a; exact hh _ hb (by omega)
    have h' : b=G.R := by omega
    subst b; rw [cost_symm]; exact hh _ ha (by omega)
  split_ifs with h₃ h₄ h₅
  · simpa using hp
  · simpa using hhigh h₄
  · simpa using hlow h₃
  · omega

set_option maxHeartbeats 1000000 in
theorem cut_budget {u v : ℝ} (hn : ¬G.has (G.R-1) ∨ ¬G.has (G.R+1))
    (hl : ∀ a, G.has a → a < G.R → u ≤ cost G.R a G.R)
    (hh : ∀ b, G.has b → G.R < b → v ≤ cost G.R G.R b) :
    (boundary G.LS G.E:ℝ)*u + (boundary G.HS G.E:ℝ)*v ≤ 1 := by
  have hR : 2 ≤ G.R := by have := G.large; omega
  refine le_trans ?_ (totalCost_budget hR G.valid G.budget)
  have h : ∀ es : Edges, (∀ e ∈ es, e ∈ G.E) →
      (boundary G.LS es:ℝ)*u + (boundary G.HS es:ℝ)*v ≤
      totalCost G.R (es.map fun p => (degree G.E p.1, degree G.E p.2)) := by
    intro es
    induction es with
    | nil => simp [boundary,totalCost]
    | cons p es ih =>
      intro hm
      obtain ⟨x,y⟩ := p
      have hm' := hm (x,y) (by simp)
      obtain ⟨hxy,hy⟩ : x < y ∧ y < G.n := G.valid.2.2.1 _ hm'
      have hx := Nat.lt_trans hxy hy
      specialize ih (fun e he => hm e (by simp [he]))
      have hp : (degree G.E x,degree G.E y) ∈ ends G.E := List.mem_map.mpr ⟨_,hm',rfl⟩
      have he := G.cut_edge hn hl hh (G.occurs hx) (G.occurs hy)
        (edge_budget (p:=(degree G.E x,degree G.E y)) hR G.valid G.budget hp)
      simp only [boundary,G.ls_mem hx,G.ls_mem hy,Nat.cast_add,G.hs_mem hx,
        G.hs_mem hy,List.map_cons,totalCost,List.sum_cons] at ih ⊢
      linarith only [ih,he]
  exact h G.E (fun _ h => h)

end Prizmic.Candidate
end

#print axioms Prizmic.Candidate.cut_budget
#print axioms Prizmic.Candidate.even_low_outside

