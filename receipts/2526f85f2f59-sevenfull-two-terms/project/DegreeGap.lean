import DegreeMass

noncomputable section
namespace Prizmic.Candidate

variable (G : Candidate)

theorem nonregular : ∃ d, G.has d ∧ d ≠ G.R := by
  by_contra! h
  have he : G.mass (fun d => (d:ℤ)-G.R) = G.mass (fun _ => (0:ℤ)) :=
    G.mass_congr (fun d hd => by rw [h d hd]; simp)
  rw [G.mass_above] at he
  have hz : G.mass (fun _ => (0:ℤ)) = 0 := by simpa using G.mass_linear 0 0
  have := G.basic
  omega

theorem has_low : ∃ d, G.has d ∧ d < G.R := by
  by_contra! h
  obtain ⟨d,hd,hn⟩ := G.nonregular
  have hh := h d hd
  have hm := G.one_class (f:=fun e => (e:ℤ)-G.R)
    (fun e he => by dsimp only; have := h e he; omega) hd
  dsimp only at hm
  rw [G.mass_above] at hm
  have hz := G.basic
  have hpos : (1:ℤ) ≤ (d:ℤ)-G.R := by omega
  have h₁ := mul_le_mul_of_nonneg_right hpos (show (0:ℤ) ≤ (d:ℤ)+1 by omega)
  omega

theorem has_high : ∃ d, G.has d ∧ G.R < d := by
  by_contra! h
  obtain ⟨d,hd,hn⟩ := G.nonregular
  have hh := h d hd
  have hm := G.one_class (f:=fun e => (G.R:ℤ)-e)
    (fun e he => by dsimp only; have := h e he; omega) hd
  dsimp only at hm
  rw [G.mass_below] at hm
  have hz := G.basic
  have hpos : (0:ℤ) ≤ (G.R:ℤ)-d-1 := by omega
  have h₁ : (G.R:ℤ) ≤ ((G.R:ℤ)-d)*(d+1) := by
    linarith only [mul_nonneg hpos (Int.natCast_nonneg d)]
  omega

theorem endpoints {p : Edge} (hp : p ∈ ends G.E) : G.has p.1 ∧ G.has p.2 := by
  obtain ⟨⟨u,v⟩,he,rfl⟩ := List.mem_map.mp hp
  obtain ⟨h₁,h₂⟩ := G.valid.2.2.1 _ he
  exact ⟨G.occurs (Nat.lt_trans h₁ h₂), G.occurs h₂⟩

theorem gap {a b j : ℕ} (ha : G.has a) (hb : G.has b)
    (ha' : a ≤ j) (hb' : j < b) (hj : j < G.R) :
    ∃ x y, G.has x ∧ G.has y ∧ x ≤ j ∧ j < y ∧ y ≤ x+2 := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  obtain ⟨p,hp,h⟩ := crossing_exists (G.valid.2.2.2 u hu v hv) ha' hb'
  obtain ⟨hx,hy⟩ := G.endpoints hp
  obtain ⟨hx',hy'⟩ := ends_positive hp
  have hc := edge_budget (R:=G.R) (by have := G.large; omega) G.valid G.budget hp
  rcases h with h|h
  · exact ⟨p.1,p.2,hx,hy,h.1,h.2,jump_bound G.large hx' hy' (by omega) hc⟩
  · rw [cost_symm] at hc
    exact ⟨p.2,p.1,hy,hx,h.1,h.2,jump_bound G.large hy' hx' (by omega) hc⟩

theorem near_low :
    ∃ a, G.has a ∧ a < G.R ∧ G.R ≤ a+2 := by
  obtain ⟨a,ha,ha'⟩ := G.has_low
  obtain ⟨b,hb,hb'⟩ := G.has_high
  obtain ⟨x,y,hx,_,hx',hy',hxy⟩ := G.gap (j:=G.R-1) ha hb (by omega) (by omega) (by omega)
  exact ⟨x,hx,by omega,by omega⟩

theorem no_middle_near (hm : ¬G.has G.R) : G.has (G.R-1) ∧ G.has (G.R+1) := by
  obtain ⟨a,ha,ha'⟩ := G.has_low
  obtain ⟨b,hb,hb'⟩ := G.has_high
  obtain ⟨x,y,hx,hy,hx',hy',hxy⟩ := G.gap (j:=G.R-1) ha hb (by omega) (by omega) (by omega)
  have hne : y ≠ G.R := by intro e; exact hm (e ▸ hy)
  exact ⟨by rwa [show G.R-1=x by omega], by rwa [show G.R+1=y by omega]⟩

theorem second_low {a : ℕ} (ha : G.has a) (ha' : a < G.R-1) :
    ∃ b, G.has b ∧ b < G.R-1 ∧ G.R ≤ b+3 := by
  obtain ⟨c,hc,hc'⟩ := G.has_high
  obtain ⟨x,y,hx,_,hx',hy',hxy⟩ := G.gap (j:=G.R-2) ha hc (by omega) (by omega) (by omega)
  exact ⟨x,hx,by omega,by omega⟩

end Prizmic.Candidate
end
#print axioms Prizmic.Candidate.near_low
#print axioms Prizmic.Candidate.second_low

