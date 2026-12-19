import CapDyad101

/-!
# A fixed positive probe from every macroscopic core

Core concentration is counted by distinct ordered pair identities, not
by distinct points of the unit square. The probe is picked from a list
depending only on the prescribed physical resolution.
-/
namespace CapStartup101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101 CapRegular101 CapHats101 CapPhysical101 CapApproach101
  CapIdent101 CapOrder101 CapBuffer101 CapSequential101 CapPick101
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {r b η δ ρ τ A : R} {μ Z : State R} {c : R×R}
  {D m m₀ : Nat} {S : Nat → Batch V I R η A D m m₀}


open CapCover101 CapCoerce101
variable {a : Tag} {L G : Tag → R} {v : View V I R η A D m m₀} {p : Prepared v}
  {t : R} {P : Batch V I R η A D m m₀}

variable {w : R} {U : List (R×R)} {l : List I}

noncomputable def posAt (P : Batch V I R η A D m m₀) (u : V×V) :=
  norm (tile P.p.J 0 P.root) (P.v.pt u)

noncomputable def bumpAt (w : R) (z : R×R) := xy z.1 (2*w) z.2 (2*w)

theorem bump_nonneg (hw : 0<w) (z u : R×R) : 0 ≤ bumpAt w z u.1 u.2 :=
  OrderedRing.mul_nonneg (tent_bounds (by grind : 0≤2*w) z.1 u.1).1
    (tent_bounds (by grind : 0≤2*w) z.2 u.2).1

theorem bump_lip (hw : 0<w) (z : R×R) : Lip (2*w+2*w) (bumpAt w z) :=
  lip_xy (by grind) (by grind) _ _

theorem bump_high (hw : 0<w) {z u : R×R} (h : dist u z≤w) :
    w*w ≤ bumpAt w z u.1 u.2 := by
  have hv (x y : R) (hx : Box w (x-y)) : w ≤ tent y (2*w) x := by
    unfold Box at hx
    unfold tent
    split <;> split <;> grind
  have hh := (dist_le _ _ _).mp h
  exact mul_le (by grind) (by grind) (hv _ _ hh.1) (hv _ _ hh.2)

theorem bump_near {z u : R×R} (hp : 0 < bumpAt w z u.1 u.2) : dist u z ≤ 2*w := by
  unfold bumpAt xy at hp
  exact (dist_le _ _ _).mpr ⟨tent_mem (by intro h;rw [h] at hp;grind),
    tent_mem (by intro h;rw [h] at hp;grind)⟩

def Net (w : R) (U : List (R×R)) :=
  0<U.length ∧ ∀ x, Deep (CapProduct101.unit R) x → ∃ z ∈ U, dist x z ≤ w

theorem net (ha : Accumulates R) (hw : 0<w) : ∃ U, Net w U := by
  obtain ⟨Z,hZ,hc⟩ := grid_cover ha hw
  refine ⟨cart Z Z,⟨by rw [cart_len];exact Nat.mul_pos hZ hZ,?_⟩⟩
  intro x hx
  unfold Deep CapProduct101.unit at hx
  dsimp only at hx
  obtain ⟨a,ha,h₁⟩ := hc x.1 (by unfold Box;grind)
  obtain ⟨b,hb,h₂⟩ := hc x.2 (by unfold Box;grind)
  exact ⟨_,cart_mem ha hb,(dist_le _ _ _).mpr ⟨h₁,h₂⟩⟩

def marks (P : Batch V I R η A D m m₀) (l : List I) :=
  l.map (markPair P.v.q .A .B)

noncomputable def atMark (P : Batch V I R η A D m m₀) (i : I) :=
  norm (tile P.p.J 0 P.root) (P.v.w i)

theorem supporting (hl : l.Sublist P.v.l)
    (hi : ∀ i ∈ l, Deep (tile P.p.J 0 P.root) (P.v.w i)) :
    (marks P l).Nodup ∧ ∀ u∈marks P l, u ∈ tileAtoms P.p P.root ∧
      ∃ i∈l, posAt P u=atMark P i := by
  have hb : Before .A .B := True.intro
  refine ⟨P.v.frame.mark_ids hb hl,?_⟩
  intro u hu
  obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hu
  obtain ⟨h₀,h₁⟩ := P.v.frame.mark_point hb (hl.subset hi')
  have hv (j : Role) := P.v.frame.data.mem (hl.subset hi') (used j _)
  have h₂ : P.v.pt (markPair P.v.q .A .B i)=P.v.w i := h₁
  refine ⟨mem_atTag.mpr ⟨atoms_mem.mpr ⟨hv .A,hv .B,h₀⟩,?_⟩,
    i,hi',by unfold posAt atMark;rw [h₂]⟩
  rw [h₂]
  exact (hi i hi').half (tile_pos P.p.gauge.pos 0 P.root)

theorem one_core {K : Nat} {β : R} (hw : 0<w) (hu : Net w U)
    (hb : 0<β) (hb' : β*(cnt R U.length*cnt R K)≤w*w)
    (hl : l.Sublist P.v.l)
    (hi : ∀ i ∈ l, Deep (tile P.p.J 0 P.root) (P.v.w i))
    (hc : P.p.H P.root ≤ K*l.length) :
    ∃ z ∈ U, β ≤ CapApproach101.sample P (bumpAt w z) ∧
      ∃ i ∈ l, dist (atMark P i) z ≤ 2*w := by
  obtain ⟨hn,hs⟩ := supporting hl hi
  let L := marks P l
  let val := fun (z : R×R) (u : V×V) => bumpAt w z (posAt P u).1 (posAt P u).2
  let M := fun z => mass L (val z)
  have hv (z : R×R) (u : V×V) : 0 ≤ val z u := bump_nonneg hw z _
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos hu.1
  obtain ⟨z,hz,_,hm⟩ := last_of_list U M (fun _ => True) ⟨y,hy,True.intro⟩
  have h₁ : cnt R L.length*(w*w) ≤ cnt R U.length*M z := by
    have hmax := mass_le U (f:=M) (g:=fun _ => M z) (fun t ht => hm t ht True.intro)
    rw [mass_const] at hmax
    refine Std.IsPreorder.le_trans _ _ _ ?_ hmax
    unfold M
    rw [swap_mass,←mass_const]
    apply mass_le
    intro u h
    obtain ⟨i,hi',he⟩ := (hs u h).2
    have hd : Deep (CapProduct101.unit R) (posAt P u) := by
      rw [he]
      exact norm_deep (tile_pos P.p.gauge.pos 0 P.root) (hi _ hi')
    obtain ⟨t,ht,hg⟩ := hu.2 _ hd
    exact Std.IsPreorder.le_trans _ _ _ (bump_high hw hg)
      (one_term (f:=fun t => val t u) (fun _ _ => hv _ u) ht)
  have h₂ : counts P.p P.root ≤ cnt R K*cnt R L.length := by
    have h := cnt_mono (R:=R) hc
    rw [cnt_mul] at h
    unfold L marks
    rw [List.length_map]
    exact h
  have h₃ : β*counts P.p P.root ≤ M z := by
    have h₄ := OrderedRing.mul_le_mul_of_nonneg_right hb' (cnt_nonneg (R:=R) L.length)
    have h₅ := OrderedRing.mul_le_mul_of_nonneg_left h₂
      (OrderedRing.mul_nonneg (by grind : 0≤β) (cnt_nonneg (R:=R) U.length))
    apply le_mul_cancel (cnt_pos (R:=R) hu.1)
    grind
  have h₄ : M z ≤ counts P.p P.root*CapApproach101.sample P (bumpAt w z) := by
    change M z ≤ cnt R (tileAtoms P.p P.root).length*mean (tileAtoms P.p P.root) (val z)
    rw [expand_mean]
    exact mass_inj L _ id (val z) (hv z) hn (fun u h => (hs u h).1) (fun _ _ _ _ h => h)
  refine ⟨z,hz,le_mul_cancel P.populated (by grind),?_⟩
  apply Classical.byContradiction
  intro h
  have h₅ : M z ≤ 0 := by
    rw [←mass_zero L]
    apply mass_le
    intro u hu'
    obtain ⟨i,hi',he⟩ := (hs u hu').2
    apply Classical.byContradiction
    intro hh
    have hn' : 0 < val z u := by grind
    exact h ⟨i,hi',by rw [←he]; exact bump_near hn'⟩
  have := OrderedRing.mul_pos hb P.populated
  grind

def Pair (ρ w : R) (c d : R×R) :=
  ∀ x y, CapScalar101.Near (2*w) c x → CapScalar101.Near (2*w) d y →
    Inside (1/16) x ∧ x≠y ∧ CapScalar101.Near ρ x y

def Seed (ρ w β : R) (U : List (R×R)) (P : Batch V I R η A D m m₀) :=
  ∃ c∈U, ∃ d∈U, Pair ρ w c d ∧
    β ≤ CapApproach101.sample P (bumpAt w c) ∧ β ≤ CapApproach101.sample P (bumpAt w d)

theorem pair_of_marks (hA : 48≤A) (hρ : 6≤A*ρ) (hw : 0<w) (hw' : 1024*A*w≤1)
    {d u z : R×R} (hu : Deep (CapProduct101.unit R) u)
    (hg : 1≤8*A*dist u z) (hh : A*dist u z≤3)
    (hc : dist u c≤2*w) (hd : dist z d≤2*w) : Pair ρ w c d := by
  intro x y hx hy
  have ha : 0<A := by grind
  have h₁ : dist u x ≤ 4*w := by
    have := (dist_le _ _ _).mpr (show square (2*w) c x from hx)
    have := triangle u c x
    grind
  have h₂ : dist z y ≤ 4*w := by
    have := (dist_le _ _ _).mpr (show square (2*w) d y from hy)
    have := triangle z d y
    grind
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hA (by grind : 0≤w)
  have h₄ : Inside (1/16) x := by
    have h := (dist_le _ _ _).mp h₁
    have h₅ := Field.div_mul_cancel (x:=(1:R)) (by grind : (16:R) ≠ 0)
    unfold Deep CapProduct101.unit at hu
    dsimp only at hu
    unfold square Box at h
    unfold Inside
    grind
  refine ⟨h₄,?_,?_⟩
  · intro he
    subst y
    have h₅ := triangle u x z
    rw [CapShell101.symm x z] at h₅
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (show dist u z≤8*w by grind) (show 0≤A by grind)
    grind
  change square ρ x y
  apply (dist_le _ _ _).mp
  have h₅ := triangle x u y
  rw [CapShell101.symm x u] at h₅
  have h₆ := triangle u z y
  have := OrderedRing.mul_le_mul_of_nonneg_left
    (show dist x y ≤ dist u z+8*w by grind) (show 0≤A by grind)
  apply le_mul_cancel ha
  grind

theorem close_marks (hA : 48≤A) {e : Entry V I R} (ha : P.root=e.2)
    {j : Nat} (he : P.p.Admissible j e)
    {f g : I} (hf : f∈e.1.inner) (hg : g∈e.1.outer) :
    A*dist (atMark P f) (atMark P g) ≤ 3 := by
  let u := P.v.w f
  let z := P.v.w g
  let y := P.v.w e.1.center
  have h₀ : dist u z ≤ 3*e.1.radius := by
    have h₁ : 4*dist u y ≤ e.1.radius := he.ready.data.near f hf
    have h₂ : dist z y ≤ 2*e.1.radius := (he.ready.data.far g hg).2
    have h₃ := triangle u y z
    rw [CapShell101.symm y z] at h₃
    have := he.ready.data.pos
    grind
  have h := OrderedRing.mul_le_mul_of_nonneg_left h₀ (show 0≤A by grind)
  have hp := tile_pos P.p.gauge.pos 0 e.2
  have he' := congrArg (fun x => A*x) (norm_gap hp u z)
  have hlow := he.placement.low
  unfold atMark
  rw [ha]
  apply le_mul_cancel hp
  unfold u z at *
  grind

theorem seeded (hA : 48≤A) (hρ : 6≤A*ρ) (hw : 0<w) (hw' : 1024*A*w≤1)
    {β : R} (hu : Net w U) (hb : 0<β) (hb' : β*(cnt R U.length*cnt R (3072*D*m))≤w*w)
    {e : Entry V I R} (ha : P.root=e.2) {j : Nat} (he : P.p.Admissible j e) :
    Seed ρ w β U P := by
  have h₁ : P.p.H P.root ≤ 3072*D*m*e.1.inner.length := by
    rw [ha]
    exact he.bounds.cores.1
  have h₂ : P.p.H P.root ≤ 3072*D*m*e.1.outer.length := by
    rw [ha]
    exact he.bounds.cores.2
  obtain ⟨c,hc,hc',f,hf,hf'⟩ := one_core hw hu hb hb'
    (he.ready.data.inner.trans he.ready.records)
    (fun i hi => by rw [ha];exact he.placement.inner i hi) h₁
  obtain ⟨d,hd,hd',g,hg,hg'⟩ := one_core hw hu hb hb'
    (he.ready.data.outer.trans he.ready.records)
    (fun i hi => by rw [ha];exact he.placement.outer i hi) h₂
  have h := core_geometry P.p.gauge.pos he.placement hf hg
  have h₃ : Deep (CapProduct101.unit R) (atMark P f) := by
    unfold atMark
    rw [ha]
    exact h.1
  have h₄ : 1≤8*A*dist (atMark P f) (atMark P g) := by
    unfold atMark
    rw [ha]
    exact h.2.2
  exact ⟨c,hc,d,hd,pair_of_marks hA hρ hw hw' h₃ h₄
    (close_marks hA ha he hf hg) hf' hg',hc',hd'⟩

theorem buffer (ha : Accumulates R) (hA : 48≤A) (hρ : 6≤A*ρ) :
    ∃ (w β : R) (U : List (R×R)), 0<w ∧ 0<β ∧
      ∀ (P : Batch V I R η A D m m₀) (j : Nat) (e : Entry V I R),
        P.root=e.2 → P.p.Admissible j e → Seed ρ w β U P := by
  obtain ⟨w,hw,hw'⟩ := small_pos _ (by grind : (0:R)<1) (1024*A)
  obtain ⟨U,hU⟩ := net ha hw
  obtain ⟨β,hb,hb'⟩ := small_pos _ (OrderedRing.mul_pos hw hw)
    (cnt R U.length*cnt R (3072*D*m))
  exact ⟨w,β,U,hw,hb,fun _ _ _ he hu => seeded hA hρ hw (by grind) hU hb hb' he hu⟩

end CapStartup101

#print axioms CapStartup101.supporting
#print axioms CapStartup101.one_core
#print axioms CapStartup101.pair_of_marks
#print axioms CapStartup101.close_marks
#print axioms CapStartup101.seeded
#print axioms CapStartup101.buffer
