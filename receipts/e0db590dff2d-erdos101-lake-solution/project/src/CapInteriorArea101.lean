import CapPropagation101

/-!
# From physical patches to every interior Lipschitz test

For sufficiently fine dyadic grids, any sample with a nonzero coefficient
lies at an interior node and its whole tensor tent lies in a single patch.
The nonzero-coefficient restriction is important at the physical boundary.
-/
namespace CapInteriorArea101
open Lean.Grind CapChart101 CapRank101 CapBinary101 CapWide101 CapProjection101
  CapShift101 CapSupport101 CapSlide101 CapJet101
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {R : Type} [Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

open CapHats101 CapSlice101 CapPhysical101 CapPropagation101 CapMesh101 CapLocal101
variable {D I : (R → R → R) → R} {f g : R → R → R}
  {C δ ρ k h a : R}

def Interior (δ : R) (f : R → R → R) :=
  ∀ x y, f x y≠0 → Inside δ (x,y)

def Area (D I : (R → R → R) → R) (k : R) :=
  ∀ {C δ f}, 0<δ → Lip C f → Interior δ f → D f=k*I f

def Good (D I : (R → R → R) → R) (k : R) (f : R → R → R) :=
  (∃ C, Lip C f) ∧ D f=k*I f

theorem Good.add (hf : Good D I k f) (hg : Good D I k g)
    (hd : Algebra D) (hi : Algebra I) :
    Good D I k (fun x y => f x y+g x y) := by
  obtain ⟨⟨C,hc⟩,he⟩ := hf
  obtain ⟨⟨E,hg⟩,he'⟩ := hg
  refine ⟨⟨_,hc.add hg⟩,?_⟩
  rw [hd.add hc hg,hi.add hc hg]
  grind

theorem Good.scale (hf : Good D I k f) (hd : Algebra D) (hi : Algebra I) (t : R) :
    Good D I k (fun x y => t*f x y) := by
  obtain ⟨⟨C,hc⟩,he⟩ := hf
  refine ⟨⟨_,hc.scale t⟩,?_⟩
  rw [hd.scale hc t,hi.scale hc t]
  grind

theorem Good.hat (hd : Algebra D) (hi : Algebra I) {u : R → R} {b : R}
    (hh : 0<h) (hp : ∀ s, u s≠0 → Here D I (a,s) h k) :
    Good D I k (fun x y => (h⁻¹*u b)*xy a h b h x y) := by
  have hu := lip_xy (by grind : 0≤h) (by grind : 0≤h) a b
  refine ⟨⟨_,hu.scale _⟩,?_⟩
  rw [hd.scale hu,hi.scale hu]
  by_cases he : u b=0
  · grind
  have := hp b he hu (hat_here (a,b) h)
  grind

theorem Good.column (hd : Algebra D) (hi : Algebra I)
    {u : R → R} (b : R) (n : Nat) (hh : 0<h)
    (hp : ∀ s, u s≠0 → Here D I (a,s) h k) :
    Good D I k (fun x y => tent a h x * draw b h n u y) := by
  induction n generalizing b with
  | zero =>
    have he : (fun x y => tent a h x * draw b h 0 u y) =
        fun x y => (h⁻¹*u b)*xy a h b h x y := by
      funext x y
      rw [draw]
      unfold xy
      grind
    rw [he]
    exact Good.hat hd hi hh hp
  | succ n ih =>
    have he : (fun x y => tent a h x * draw b h (n+1) u y) =
        fun x y => (h⁻¹*u b)*xy a h b h x y + tent a h x * draw (b+h) h n u y := by
      funext x y
      rw [draw]
      unfold xy
      grind
    rw [he]
    exact (Good.hat hd hi hh hp).add (ih (b+h)) hd hi

theorem Good.row (hd : Algebra D) (hi : Algebra I)
    {u : R → R → R} (a : R) (n : Nat)
    (hp : ∀ s, Good D I k (fun x y => tent s h x * u s y)) :
    Good D I k (fun x y => draw a h n (fun z => u z y) x) := by
  induction n generalizing a with
  | zero => exact (hp a).scale hd hi h⁻¹
  | succ n ih => exact ((hp a).scale hd hi h⁻¹).add (ih (a+h)) hd hi

theorem Good.approx (hd : Algebra D) (hi : Algebra I)
    (n : Nat) (h : width (2:R) n ≤ ρ)
    (hp : ∀ p, Inside δ p → Here D I p ρ k)
    (ht : Interior δ f) :
    Good D I k (interp 2 f n) := by
  unfold interp CapLocal101.row tr
  apply Good.row hd hi (u:=fun s y =>
    draw (-2) (width 2 n) (count n) (f s) y)
  intro a
  apply Good.column hd hi _ _ (width_pos (by grind) n)
  exact fun s he => Here.weaken (hp (a,s) (ht a s he)) h

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem tail_eq {F G : Nat → R} {x : R} {j : Nat}
    (h : Tends F x) (he : ∀ n, j≤n → F n=G n) : Tends G x := by
  intro ε hε
  obtain ⟨m,hm⟩ := h ε hε
  refine ⟨j+m,?_⟩
  intro n hn
  rw [←he n (by omega)]
  exact hm n (by omega)

theorem interior_area (ha : Accumulates R)
    (hd : Algebra D) (hs : Stable 2 D) (hi : Algebra I) (hv : Stable 2 I)
    (hc : Covered D I k) : Area D I k := by
  intro C δ f hδ hf ht
  obtain ⟨ρ,hρ,hp⟩ := hc δ hδ
  obtain ⟨j,hj⟩ := shrink (s:=2) ha hρ
  have h₂ : (0:R)<2 := by grind
  have hl : Local (2/2) f := by
    intro x y hn
    have := ht x y hn
    have := halve (2:R)
    unfold Inside at *
    unfold Box
    grind
  have h := regular h₂ hf hl
  have h₁ := h.uniform h₂ ha
  have hx := fun n => (h.interp_ok h₂ n).lip
  have hy := fun n => (h.interp_ok h₂ n).support
  have h₄ := hs h.lip h.support hx hy h₁
  have h₅ := (tend_const k).mul (hv h.lip h.support hx hy h₁)
  apply Tends.unique _ h₅
  refine tail_eq (j:=j) h₄ ?_
  intro n hn
  have := width_antitone h₂ hn
  exact (Good.approx hd hi n (by grind : width (2:R) n≤ρ) hp ht).2

theorem signed_interior (ha : Accumulates R)
    (hd : Algebra D) (hs : Stable 2 D) (hi : Algebra I) (hv : Stable 2 I)
    (hp : Full I) (h : Plain D I) :
    ∃ k, Area D I k := by
  obtain ⟨k,hk⟩ := plain ha hp h
  exact ⟨k,interior_area ha hd hs hi hv hk⟩

theorem positive_interior (ha : Accumulates R)
    (hd : Algebra D) (hs : Stable 2 D) (hi : Algebra I) (hv : Stable 2 I)
    (hp : Full I) (hD : Positive D) (h : Trigger D I)
    {p : R×R} (hc : Inside δ p) (hz : Spot D p)
    (hρ : 0<ρ) (h₀ : ∃ j, Here D I p ρ j) :
    ∃ k, 0<k ∧ Area D I k ∧ ∀ {ε q}, Inside ε q → Spot D q := by
  obtain ⟨k,hk,hk'⟩ := start ha hp hD h hc hz hρ h₀
  exact ⟨k,hk,interior_area ha hd hs hi hv hk',fun hq => covered_spot hp hD hk hk' hq⟩

end
end CapInteriorArea101

#print axioms CapInteriorArea101.interior_area
#print axioms CapInteriorArea101.signed_interior
#print axioms CapInteriorArea101.positive_interior
