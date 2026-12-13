import CapDefects101
import CapRobust101
import CapQuad101
/-!
# The connected arithmetic samples produced by a stationary snapshot

No re-sampling and no conditional choice kernel are required. The
choice of any component with a retained mark is made *after* the
uniform bounds. Every finite vertex/edge list is a restriction of
the same identity functions.
-/
namespace CapChosen101
open CapBits101 CapSquare101 CapRef101 CapFoot101 CapDensity101 CapEntry101
  CapChart101 CapCluster101 CapRoutes101 CapRobust101 CapQuad101
  CapDefects101 CapCanvas101 CapAD101 Filter
noncomputable section
open Classical
variable {ν:Code} {L M χ:Ref→Prop} {d D m q n J K e:ℕ}
  {a b p r u:Ref} {i j:Role} {V I:Type}
  {F:Series V I ℝ} {tests:ℕ→Tests I}

def A (ν:Code) (L:Ref→Prop) (D:ℕ) := (carriers ν L D).toList
def B (ν:Code) (L:Ref→Prop) (d D:ℕ) := A ν L (scale d*D)
def T (ν:Code) (L M:Ref→Prop) (d D:ℕ) :=
  (inner ν L M (scale d*D)).toList

def ID (L:Ref→Prop) (a:Ref) := L a ∧ col a=0

theorem A_nodup : (A ν L D).Nodup := Finset.nodup_toList _
theorem B_nodup : (B ν L d D).Nodup := Finset.nodup_toList _
theorem T_nodup : (T ν L M d D).Nodup := Finset.nodup_toList _

theorem scale_bound (d D:ℕ) : D≤scale d*D := by
  have h : 1≤scale d := by unfold scale;omega
  simpa using Nat.mul_le_mul_right D h

theorem A_mono (hν:Limit ν) (h:m≤D) : A ν L m ⊆ A ν L D :=
  fun _ ha => Finset.mem_toList.mpr (carriers_mono hν h (Finset.mem_toList.mp ha))

theorem subset (hν:Limit ν) : A ν L D ⊆ B ν L d D :=
  A_mono hν (scale_bound _ _)

theorem B_mono (hν:Limit ν) (h:m≤D) : B ν L d m ⊆ B ν L d D :=
  A_mono hν (Nat.mul_le_mul_left _ h)

theorem T_mono (C:Core ν L M q) (h:m≤D) : T ν L M d m ⊆ T ν L M d D :=
  fun _ hp => Finset.mem_toList.mpr (C.inner_mono (Nat.mul_le_mul_left _ h)
    (Finset.mem_toList.mp hp))

theorem A_mem (hν:Limit ν) (ha:a∈A ν L D) : ID L a := by
  have h := (mem_carriers hν).mp (Finset.mem_toList.mp ha)
  exact ⟨h.1,h.2.1⟩

theorem B_mem (hν:Limit ν) (ha:a∈B ν L d D) : ID L a := A_mem hν ha

theorem T_mem (C:Core ν L M q) (hp:p∈T ν L M d D) : M p :=
  (C.mem_inner.mp (Finset.mem_toList.mp hp)).1

theorem endpoints (C:Core ν L M q) (hp:p∈T ν L M d D) :
    (E ν p).a ∈ B ν L d D ∧ (E ν p).b ∈ B ν L d D ∧
    (E ν p).c ∈ B ν L d D ∧ (E ν p).d ∈ B ν L d D :=
  vertices C (Finset.mem_toList.mp hp)

theorem eventual_id (C:Core ν L M q) (hd:1024≤d) (ha:ID L a) :
    ∀ᶠ D:ℕ in atTop, a∈A ν L D := by
  filter_upwards [eventual_entry C.lim hd (C.tick a ha.1) ha.1 ha.2 (C.rich a ha.1)]
    with D h
  exact Finset.mem_toList.mpr h.1

theorem eventual_edge (C:Core ν L M q) (hd:1024≤d) (hp:M p) :
    ∀ᶠ D:ℕ in atTop, p∈T ν L M d D := by
  filter_upwards [C.eventual_mark hd hp] with D h
  exact Finset.mem_toList.mpr (C.inner_mono (scale_bound d D) h)

theorem route_restrict (hr:Route ν M a b) (ha:Route ν M u a) :
    Route ν (localM ν M u) a b := by
  induction hr with
  | stay hs => exact .stay hs
  | step hm hx hy => exact .step ((local_iff hm hx).mpr ha) hx hy
  | join hab _ ih ih' => exact (ih ha).join (ih' (ha.join hab))

theorem mixed_iff : mixed (E ν p) χ ↔ Mixed ν χ p := by
  constructor
  · rintro ⟨a,b,ha,hb,hχ,hχ'⟩
    obtain ⟨i,rfl⟩ := attends_corner.mp ha
    obtain ⟨j,rfl⟩ := attends_corner.mp hb
    exact ⟨i,j,hχ,hχ'⟩
  rintro ⟨i,j,hχ,hχ'⟩
  exact ⟨_,_,attends_corner.mpr ⟨i,rfl⟩,attends_corner.mpr ⟨j,rfl⟩,hχ,hχ'⟩

theorem color_pop :
    (colored ν L M (scale d*D) χ).card =
      pop (T ν L M d D) (fun p => mixed (E ν p) χ) := by
  rw [T,pop_eq,colored]
  congr 1
  ext p
  simp only [Finset.mem_filter,mixed_iff]

theorem rate (C:Core ν L M q) (hd:1024≤d) (ha:ID L a) :
    ∀ᶠ D:ℕ in atTop, D ≤ 2*d*q*pop (T ν L M d D) (fun p => CapVal101.attends (E ν p) a) := by
  filter_upwards [C.rate hd ha.1 ha.2] with D hD
  rw [T,pop_eq]
  apply le_trans hD
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hin,h⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨C.inner_mono (scale_bound _ _) hin,(inc_iff C h.2.2.1).mpr h⟩

def Robust (ν:Code) (L M:Ref→Prop) (d:ℕ) :=
  ∀e:ℕ,∃k:ℕ,∀ᶠ D:ℕ in atTop,∀χ:Ref→Prop,
    D≤e*pop (A ν L D) χ → D≤e*pop (A ν L D) (fun x => ¬χ x) →
    D^2≤k*pop (T ν L M d D) (fun p => mixed (E ν p) χ)

structure Sample (ν:Code) (L M:Ref→Prop) (d q K:ℕ) : Prop where
  core : Core ν L M q
  large : 1024≤d
  pos : 0<K
  nonempty : ∃p,M p
  connected : ∀a b,L a → L b → Route ν M a b
  generated : Generated ν L M
  upper : ∀D:ℕ,d≤D → (B ν L d D).length≤K*D
  density : ∀ᶠ D:ℕ in atTop,D^2≤K*(T ν L M d D).length
  rate : ∀a,ID L a → ∀ᶠ D:ℕ in atTop,
    D≤K*pop (T ν L M d D) (fun p => CapVal101.attends (E ν p) a)
  robust : Robust ν L M d

theorem from_snapshot (S:Snapshot F tests ν d q) (u:Ref) (hp:localM ν (Marks q ν) u p) :
    ∃K:ℕ,Sample ν (localL ν (Lines q ν) (Marks q ν) u) (localM ν (Marks q ν) u)
      d (CapDefects101.cost q) K := by
  have hd := S.d_large
  have hq : 0<CapDefects101.cost q := by have := S.pos;unfold CapDefects101.cost;omega
  have C : Core ν (Lines q ν) (Marks q ν) (CapDefects101.cost q) :=
    ⟨S.limit,fun _ h => h.1,fun _ h => h.1,
      fun h => S.closed h,fun h => S.owners h,S.rate⟩
  have C' := local_core C u
  have hg : CapRobust101.Rare ν (gap ν (Marks q ν)) := S.gap_small
  have hb : ∀m,CapRobust101.Rare ν (busy ν m) := S.busy_small
  obtain ⟨c,hc⟩ := S.line_bound
  obtain ⟨k,hk⟩ := CapRobust101.density C S.across hd hp hg hb
  let K := c*scale d + k + 2*d*CapDefects101.cost q + 1
  refine ⟨K,C',hd,by unfold K;omega,⟨p,hp⟩,?_,?_,?_,?_,?_,?_⟩
  · intro a b ha hb
    exact route_restrict ((ha.2.flip S.limit).join hb.2) ha.2
  · exact local_seed C hd hq u (enough (by omega) S.rare)
  · intro D hD
    rw [B,A,Finset.length_toList]
    apply (Finset.card_le_card (local_carriers S.limit u)).trans
    apply (hc _ (le_trans hD (scale_bound d D))).trans
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right D (by unfold K;omega)
  · filter_upwards [hk] with D hD
    rw [T,Finset.length_toList]
    exact hD.trans (Nat.mul_le_mul_right _ (by unfold K;omega))
  · intro a ha
    filter_upwards [rate C' hd ha] with D hD
    exact hD.trans (Nat.mul_le_mul_right _ (by unfold K;omega))
  intro e
  obtain ⟨k',hk'⟩ := CapRobust101.robust C S.across hd hp hg hb e
  refine ⟨k',?_⟩
  filter_upwards [hk'] with D hD χ hx hy
  rw [A,pop_eq] at hx hy
  rw [←color_pop]
  exact hD χ hx hy

theorem extract (S:Snapshot F tests ν d q) :
    ∃ (L M:Ref→Prop) (K:ℕ),Sample ν L M d (CapDefects101.cost q) K ∧
      (∀a,L a → Lines q ν a) ∧ (∀p,M p → Marks q ν p) ∧
        ∃i:ℕ,M (point i) := by
  obtain ⟨i,hi⟩ := S.original
  have h := corner_spec S.limit hi.1 .A
  let u := corner ν (point i) .A
  have hm : localM ν (Marks q ν) u (point i) :=
    (local_iff hi h.2.1).mpr (.stay (S.limit.same_self (role_own S.limit h.2.1).1))
  obtain ⟨K,hK⟩ := from_snapshot S u hm
  exact ⟨_,_,K,hK,fun _ ha => ha.1,fun _ hp => hp.1,i,hm⟩

def quads (ν:Code) (L M:Ref→Prop) (d D:ℕ) :=
  (T ν L M d D).map (E ν)

theorem quad_pop (P:Quad Ref→Prop) :
    pop (quads ν L M d D) P = pop (T ν L M d D) (fun p => P (E ν p)) := by
  simp only [quads,pop,CapAD101.mass,List.map_map,Function.comp_def]

theorem quad_nodup (C:Core ν L M q) :
    (quads ν L M d D).Nodup :=
  CapQuad101.nodup C.lim T_nodup (fun p hp => C.mark p (T_mem C hp))

theorem quad_mono (C:Core ν L M q) (h:m≤D) :
    quads ν L M d m ⊆ quads ν L M d D := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  exact List.mem_map.mpr ⟨p,T_mono C h hp,rfl⟩

theorem quad_props (C:Core ν L M q) {e:Quad Ref} (he:e∈quads ν L M d D) :
    proper e ∧ e.a∈B ν L d D ∧ e.b∈B ν L d D ∧ e.c∈B ν L d D ∧ e.d∈B ν L d D := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  exact ⟨proper_edge C.lim (C.mark p (T_mem C hp)),endpoints C hp⟩

theorem quad_unique (C:Core ν L M q) {e f:Quad Ref}
    (he:e∈quads ν L M d D) (hf:f∈quads ν L M d D) (hne:a≠b)
    (ha:CapVal101.attends e a) (hb:CapVal101.attends e b)
    (ha':CapVal101.attends f a) (hb':CapVal101.attends f b) : e=f := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
  exact congrArg (E ν) (CapQuad101.unique C.lim (C.mark p (T_mem C hp))
    (C.mark r (T_mem C hr)) hne ha hb ha' hb')

namespace Sample

variable (H:Sample ν L M d q K)
include H

theorem quad_density : ∀ᶠ D:ℕ in atTop,D^2≤K*(quads ν L M d D).length := by
  simpa only [quads,List.length_map] using H.density

theorem quad_rate (ha:ID L a) :
    ∀ᶠ D:ℕ in atTop,D≤K*pop (quads ν L M d D) (fun e => CapVal101.attends e a) := by
  simpa only [quad_pop] using H.rate a ha

theorem quad_robust (e:ℕ) :
    ∃k:ℕ,∀ᶠ D:ℕ in atTop,∀χ:Ref→Prop,
      D≤e*pop (A ν L D) χ → D≤e*pop (A ν L D) (fun x => ¬χ x) →
      D^2≤k*pop (quads ν L M d D) (fun f => mixed f χ) := by
  simpa only [quad_pop] using H.robust e

theorem seed_rates :
    ∃ seed:List Ref, seed.Nodup ∧ (∀a∈seed,ID L a) ∧
      (∀a,ID L a → ∃n,CapSeed101.Built (Inc ν L M) seed n a) ∧
      ∀ᶠ D:ℕ in atTop, ∀a∈seed,a∈A ν L D ∧
        D≤K*pop (quads ν L M d D) (fun e => CapVal101.attends e a) := by
  obtain ⟨s,hs,hl,h⟩ := H.generated
  refine ⟨s,hs,hl,fun a ha => h a ha.1 ha.2,?_⟩
  have h' : ∀ᶠ D:ℕ in atTop, ∀a∈s.toFinset,a∈A ν L D ∧
        D≤K*pop (quads ν L M d D) (fun e => CapVal101.attends e a) := by
    apply (eventually_all_finset _).mpr
    intro a ha
    have hID := hl a (List.mem_toFinset.mp ha)
    exact (eventual_id H.core H.large hID).and (H.quad_rate hID)
  simpa only [List.mem_toFinset] using h'

end Sample
end
end CapChosen101

