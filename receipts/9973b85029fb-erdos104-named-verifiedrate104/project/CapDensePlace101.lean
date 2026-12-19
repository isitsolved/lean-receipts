import CapFramePlace101
/-!
# Dense marked sublists with simultaneous large-place separation
-/
namespace CapLattice101
open CapVal101 Matrix CapBits101 CapRef101 CapDensity101 CapCluster101
  CapChosen101 CapMajority101 CapQuad101 CapEscape101 CapAD101 CapEntry101 Filter
  CapFoot101 CapSquare101 CapRoutes101 CapChart101 CapCoordinates101
  CapGaugedRows101 CapSeedField101 CapCanvas101 CapAnchorForms101 CapProtect101
noncomputable section
open Classical
variable {k V I:Type} [Field k] {r:ℕ}
  {ν:Code} {L M:Ref→Prop} {d D q K g c m p₀:ℕ} {P:ℕ→Place k→Prop}
  {s:Site} {a b p u:Ref} {v:Place k} {F:Series V I ℝ} {tests:ℕ→Tests I}

def SplitEdges {α ι:Type} [Fintype ι] (v:Place k) (X:α→ι→k) (G:List (Quad α)) :=
  ∀e∈G,∀a b,CapVal101.inner e a b → Separated v (X a) (X b)

def LargePlaces {α ι:Type} [Fintype ι] [DecidableEq ι]
    (P:ℕ→Place k→Prop) (p₁:ℕ) (X:α→ι→k) (G:List (Quad α)) :=
  ∀l≥p₁,∀v,P l v → ∃U:Matrix ι ι k,U.det≠0 ∧ SplitEdges v (act U X) G

def centeredQuads (P:ℕ→Place k→Prop) (X:Ref→Fin r→k)
    (ν:Code) (L M:Ref→Prop) (d c D p₀:ℕ) :=
  ((CapChosen101.T ν L M d D).filter
    (fun p => decide (Centered P X ν L M c D p₀ p))).map (E ν)

theorem centered_sub {X:Ref→Fin r→k} :
    (centeredQuads P X ν L M d c D p₀).Sublist (quads ν L M d D) :=
  List.Sublist.map _ List.filter_sublist

theorem centered_of_mem {X:Ref→Fin r→k} {e:Quad Ref}
    (he:e∈centeredQuads P X ν L M d c D p₀) :
    ∃p,Centered P X ν L M c D p₀ p ∧ E ν p=e := by
  obtain ⟨p,hp,he'⟩ := List.mem_map.mp he
  exact ⟨p,of_decide_eq_true (List.mem_filter.mp hp).2,he'⟩

theorem centered_length {X:Ref→Fin r→k} {S:Finset Ref} (C:Core ν L M q)
    (hs:∀e∈S,Centered P X ν L M c D p₀ e) :
    S.card ≤ (centeredQuads P X ν L M d c D p₀).length := by
  have hd : 2*D≤CapRobust101.scale d*D :=
    Nat.mul_le_mul_right _ (by unfold CapRobust101.scale;omega)
  rw [centeredQuads,List.length_map,←Finset.length_toList]
  apply (Finset.nodup_toList S).length_le_of_subset
  intro e he
  have hh := hs e (Finset.mem_toList.mp he)
  exact List.mem_filter.mpr
    ⟨Finset.mem_toList.mpr (C.inner_mono hd (hh.mem C)),decide_eq_true hh⟩

theorem centered_split {X Y:Ref→Fin r→k} (C:Core ν L M q)
    (h:∀p,Centered P X ν L M c D p₀ p → SplitFour v Y (corner ν p)) :
    SplitEdges v Y (centeredQuads P X ν L M d c D p₀) := by
  intro e he a b hab
  obtain ⟨hp,hv⟩ := quad_props C (centered_sub.subset he)
  have hne := (inner_data hp hv hab).2.2
  obtain ⟨p,hh,rfl⟩ := centered_of_mem he
  obtain ⟨ha,hb⟩ := inner_attends hab
  obtain ⟨i,rfl⟩ := attends_corner.mp ha
  obtain ⟨j,rfl⟩ := attends_corner.mp hb
  exact h p hh i j (fun h' => hne (congrArg _ h'))

theorem sub_unique {G:List (Quad Ref)} (C:Core ν L M q)
    (h:G.Sublist (quads ν L M d D)) : UniquePairs G := by
  rintro e he f hf ⟨a,b⟩ hp hp'
  obtain ⟨hr,hv⟩ := quad_props C (h.subset he)
  have hne := (inner_data (a:=a) (b:=b) hr hv (.inl hp)).2.2
  obtain ⟨ha,hb⟩ := inner_attends (a:=a) (b:=b) (e:=e) (.inl hp)
  obtain ⟨ha',hb'⟩ := inner_attends (a:=a) (b:=b) (e:=f) (.inl hp')
  exact quad_unique C (h.subset he) (h.subset hf) hne ha hb ha' hb'

/-- A single dense sublist at fixed radius, before selecting small-place
constraints. Both the sublist and the prime cutoff are independent of v. -/
structure DenseWindow (P:ℕ→Place k→Prop) (X:Ref→Fin r→k) (ν:Code)
    (L M:Ref→Prop) (d D J p₁:ℕ) (G:List (Quad Ref)) : Prop where
  chosen : G.Sublist (quads ν L M d D)
  nodup : G.Nodup
  pairs : UniquePairs G
  density : (B ν L d D).length^2 ≤ J*G.length
  places : LargePlaces P p₁ X G

variable [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]

theorem dense_centers {b:ℕ} (aff:PhysicalAffine ℝ Ref) (H:Sample ν L M d q K)
    (T:Model F tests ν L M) (Z:Frame k ν L M r)
    (few:Joint ν L M d (ResidueTests P Z.X)) (ha:ActivePlaces P)
    (hr:∃ᶠ D:ℕ in atTop,∃S:Finset Ref,D*D ≤ b*S.card ∧
      ∀e∈S,Centered P Z.X ν L M c D p₀ e) :
    ∃p₁:ℕ,∃ᶠ D:ℕ in atTop,∃G:List (Quad Ref),
      DenseWindow P Z.X ν L M d D (K^2*b) p₁ G := by
  obtain ⟨D₀,p₁,h₁⟩ := frame_centers aff H T Z few ha c p₀
  refine ⟨p₁,?_⟩
  apply (hr.and_eventually (eventually_ge_atTop (max D₀ d))).mono
  rintro D ⟨⟨S,hs,hh⟩,hd⟩
  let G := centeredQuads P Z.X ν L M d c D p₀
  have hg : G.Sublist (quads ν L M d D) := centered_sub
  refine ⟨G,hg,hg.nodup (quad_nodup H.core),sub_unique H.core hg,?_,?_⟩
  · have hcard : S.card ≤ G.length := centered_length H.core hh
    have hbound := Nat.pow_le_pow_left (H.upper D (le_of_max_le_right hd)) 2
    rw [mul_pow,pow_two D] at hbound
    rw [Nat.mul_assoc]
    exact hbound.trans (Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_left _ hcard)))
  intro l hl v hv
  obtain ⟨U,hU,hsep⟩ := h₁ D (le_of_max_le_left hd) l hl v hv
  exact ⟨U,hU,centered_split H.core hsep⟩

end
end CapLattice101
