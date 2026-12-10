import HeZhangSphere.Parallel222SingleFractionCuts
import HeZhangSphere.Branch222FractionalCut


namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- The single-fractional construction with the actual junction and
both histories retained, for any supplied A square source. -/
theorem single_fractional_construction_with_trace (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) (unique : ∃! v : Fin n, Critical P r (center v)) :
    ∃ (u i j : Face G) (F : Fin n → ℚ) (c : Face G → ZMod 3),
      u ≠ r ∧ EndedRay P r (height P r (corner u)/6) ∧
      (∀ e : Edge G, c (left G e) ≠ c (right G e)) ∧ c i ≠ c j ∧ c i ≠ c r ∧ c j ≠ c r ∧ CommonPeakSplit P r u i j c F ∧
      Binary P F ∧ (support P F).card = 2*A.length+B.length ∧
      (∀ g, occupancyQ P F g = 1) ∧ TracedCommonBands P r u i j F := by
  obtain ⟨v,hit,single⟩ := unique
  have ends := no_fractional_peak_of_single_stop P r part ac bc cc qa qb qc ra sq none single
  rcases hit with ⟨u,h⟩|⟨u,b,t,h⟩
  · have arrive (x) (tx : Touch u.val v x) : ∃ i p : Face G,
        x ∈ i.val ∧ v ∉ i.val ∧ height P r (corner i) = height P r (corner u)+6 ∧
        Strand P r i (corner p) := by
      obtain ⟨i,xi,bi,rise,z,path⟩ := (third_entrance P r h tx).resolve_left (ends _)
      cases z with
      | corner p => exact ⟨i,p,xi,bi,rise,path⟩
      | center w =>
        obtain ⟨c,proper⟩ := face_three_color G
        exact False.elim (ends w (path.endpoint P r c proper))
    obtain ⟨F,bin,cost,unit,i,j,bands,c,proper,ij,ir,jr,peaks⟩ :=
      third_from_strands_with_traced_bands P r part ac bc cc qa qb qc h ra sq none arrive
    exact ⟨u,i,j,F,c,h.corner_ne_root P r,h.ended_ray P r,proper,ij,ir,jr,peaks,bin,cost,unit,bands⟩
  · obtain ⟨i,j,ij,bi,vi,bj,vj,⟨z,ai⟩,⟨y,aj⟩⟩ := two_thirds_strands P r h
    obtain ⟨c,proper⟩ := face_three_color G
    have peak {g z} (a : Strand P r g z) : ∃ p, Strand P r g (corner p) := by
      cases z with
      | corner p => exact ⟨p,a⟩
      | center w => exact False.elim (ends w (a.endpoint P r c proper))
    obtain ⟨p,a⟩ := peak ai
    obtain ⟨t,d⟩ := peak aj
    obtain ⟨F,bin,cost,unit,_,bands,c,proper,colors,ir,jr,peaks⟩ :=
      two_thirds_from_strands_with_traced_bands P r part ac bc cc qa qb qc h ra sq none ij bi vi bj vj a d
    exact ⟨u,i,j,F,c,h.corner_ne_root P r,h.ended_ray P r,proper,colors,ir,jr,peaks,bin,cost,unit,bands⟩

/-- The missed bond at an integral level records the matching as well
as the directional and color-count restrictions used by the cut lemmas. -/
structure SingleFractionBond (s : Face G → Bool) (M : Perfect G)
    (k : ℕ) (F : Fin n → ℚ) (A B C : List (List (Fin n))) : Prop where
  yes : ∃ g, s g = true
  no : ∃ g, s g = false
  connectedTrue : ConnectedSide (fun g => s g = true)
  connectedFalse : ConnectedSide (fun g => s g = false)
  cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
    F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ)
  charge_zero : ∀ b, charge P s b = 0
  matched : ∀ b v, Strict s b v → Strict s b (M.mate v)
  counts : ∀ b, 2 ≤ shoreCount s b A ∧ shoreCount s b A = shoreCount s b B ∧ shoreCount s b A = shoreCount s b C

/-- A forcing failure for the traced single-saddle construction gives a
real matched bond of an integral level on separated square inputs. -/
theorem single_fractional_forcing_or_bond (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) (unique : ∃! v : Fin n, Critical P r (center v))
    (separated : ¬Disk.AdjacentSquares G) :
    cfSize G (2*A.length+B.length) ∨
    ∃ (u i j : Face G) (F : Fin n → ℚ) (c : Face G → ZMod 3)
      (s : Face G → Bool) (k : ℕ) (M : Perfect G),
      u ≠ r ∧ EndedRay P r (height P r (corner u)/6) ∧
      (∀ e : Edge G, c (left G e) ≠ c (right G e)) ∧ c i ≠ c j ∧ c i ≠ c r ∧ c j ≠ c r ∧ CommonPeakSplit P r u i j c F ∧
      Binary P F ∧ (support P F).card = 2*A.length+B.length ∧
      (∀ g, occupancyQ P F g = 1) ∧ TracedCommonBands P r u i j F ∧
      SingleFractionBond P s M k F A B C ∧
      ∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ selected P r e ∧ load P F e = 0 := by
  classical
  obtain ⟨u,i,j,F,c,ur,stop,proper,ij,ir,jr,peaks,bin,cost,unit,bands⟩ :=
    single_fractional_construction_with_trace P r part ac bc cc qa qb qc ra sq none unique
  let U := support P F
  by_cases force : forcing G (primalEdges G U)
  · refine .inl ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
      by simpa [U,primalEdges] using cost,?_,force⟩
    intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact ⟨a.property,adjacent G a.val⟩
  obtain ⟨M,s,h,yes,no,ct,cf,flat,zero,matched,counts⟩ := unit_missed_bond P part ac bc cc bin unit force
  obtain ⟨e,diff⟩ : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
    by_contra! fixed
    obtain ⟨a,sa⟩ := yes
    obtain ⟨b,sb⟩ := no
    have same := dual_connected G s fixed a b
    simp [sa,sb] at same
  obtain ⟨k,hk⟩ := bands.natural_values P r ur c proper ij (src G e)
  rw [(flat e diff).1] at hk
  subst h
  refine .inr ⟨u,i,j,F,c,s,k,M,ur,stop,proper,ij,ir,jr,peaks,bin,cost,unit,bands,
    ⟨yes,no,ct,cf,flat,zero,matched,counts⟩,?_⟩
  have removed : ∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ selected P r e := by
    by_contra! stays
    let q (v : Fin n) : ℚ := level P r v
    have old (e : Edge G) (cross : s (left G e) ≠ s (right G e)) : q (src G e) = q (dst G e) :=
      congrArg Nat.cast (Classical.byContradiction (fun ne => stays e cross ne))
    obtain ⟨h,all⟩ := bond_boundary_value s q yes no ct cf old
    have mark := (all e diff).1
    have atLevel : BoundaryAt s (level P r) (level P r (src G e)) := by
      intro a cross
      obtain ⟨as,ad⟩ := all a cross
      exact ⟨Nat.cast_injective (R := ℚ) (as.trans mark.symm),
        Nat.cast_injective (R := ℚ) (ad.trans mark.symm)⟩
    exact no_unchanged_unit_bond P r part ac bc cc ra sq separated atLevel (zero _) flat unit
      (fun b => (counts b).1)
  obtain ⟨e,diff,sel⟩ := removed
  exact ⟨e,diff,sel,by obtain ⟨a,b⟩ := flat e diff; simp [load,a,b]⟩

#print axioms single_fractional_construction_with_trace
#print axioms single_fractional_forcing_or_bond
end HeZhang.FacialMap.Sphere.Branch222
