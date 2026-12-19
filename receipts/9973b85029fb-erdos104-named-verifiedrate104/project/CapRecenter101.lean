import CapLatticeEscape101
import CapNested101
import CapCircuit101
/-!
# Transport of a connected window under a change of origin

The canonical image of a shifted representative is its translated tick,
followed by the unique column-zero tick of that same carrier. This is not
in general the raw translated reference. All four owners are preserved.
-/
namespace CapLattice101
open CapVal101 Matrix CapBits101 CapRef101 CapDensity101 CapCluster101
  CapChosen101 CapMajority101 CapQuad101 CapEscape101 CapAD101 CapEntry101 Filter
  CapFoot101 CapSquare101 CapRoutes101 CapChart101
noncomputable section
open Classical
variable {F ι:Type} [Field F] [Fintype ι]
  {ν:Code} {L M N O:Ref→Prop} {d D q K g:ℕ} {X Y:Ref→ι→F}
  {s z:Site} {a b p u:Ref}

def centerMap (ν:Code) (s:Site) (a:Ref) : Ref := CapCircuit101.base ν (moveRef s a)

theorem center_spec (hν:Limit ν) (ha:hasTick (shift s ν) a) :
    same ν (moveRef s a) (centerMap ν s a) ∧ col (centerMap ν s a)=0 :=
  anchor_spec hν ((hν.coherent s (0,[a])).mp ha)

theorem center_injective (hν:Limit ν)
    (ha:hasTick (shift s ν) a) (hb:hasTick (shift s ν) b) (hc:col a=col b)
    (he:centerMap ν s a=centerMap ν s b) : a=b := by
  have h₁ := (center_spec hν ha).1
  rw [he] at h₁
  have h₂ := (hν.same_two (center_spec hν hb).1).2.2
  exact (hν.shifted s).same_column
    ((same_move hν.coherent s a b).mpr (hν.same_trans h₁ h₂)) hc

theorem center_corner (hν:Limit ν) (hp:hasMark (shift s ν) p) (i:Role) :
    centerMap ν s (corner (shift s ν) p i) = corner ν (moveRef s p) i := by
  obtain ⟨_,ho,hr⟩ := corner_spec (hν.shifted s) hp i
  obtain ⟨hs,hc⟩ := center_spec hν (role_own (hν.shifted s) ho).1
  have hm : hasMark ν (moveRef s p) := (hν.coherent s (1,[p])).mp hp
  apply vertex_unique hν _ (corner_spec hν hm i)
  exact ⟨hc,hν.same_owns hs ((owns_move hν.coherent s _ _).mp ho),
    hν.same_role hs ((hν.coherent s (roleID i+6,[_])).mp hr)⟩

theorem center_owners (hν:Limit ν) (hp:hasMark (shift s ν) p) :
    let t := E (shift s ν) p
    (⟨centerMap ν s t.a,centerMap ν s t.b,centerMap ν s t.c,centerMap ν s t.d⟩ :
        CapAD101.Quad Ref)=E ν (moveRef s p) := by
  simp only [E,center_corner hν hp]

theorem delta_plus (hs:delta D s) (hz:delta D z) : delta (2*D) (plus s z) := by
  simp only [delta,plus] at hs hz ⊢
  push_cast
  nlinarith [sq_nonneg (s.1-z.1),sq_nonneg (s.2-z.2)]

theorem center_maps (C:Core ν L M q)
    (hl:∀a,N a → L (moveRef s a)) (hs:delta D s) :
    Set.MapsTo (centerMap ν s) (carriers (shift s ν) N D) (carriers ν L (2*D)) := by
  intro a ha
  obtain ⟨hna,_,b,hsb,hb⟩ := (mem_carriers (C.lim.shifted s)).mp ha
  have hm := (same_move C.lim.coherent s a b).mp hsb
  obtain ⟨h,hc⟩ := center_spec C.lim ((C.lim.shifted s).same_two hsb).1
  exact (mem_carriers C.lim).mpr ⟨C.stable h (hl _ hna),hc,moveRef s b,
    C.lim.same_trans (C.lim.same_two h).2.2 hm,delta_plus hs hb⟩

theorem center_injOn (hν:Limit ν) :
    Set.InjOn (centerMap ν s) (carriers (shift s ν) N D) := by
  intro a ha b hb eq
  obtain ⟨_,h₁,_,h₁',_⟩ := (mem_carriers (hν.shifted s)).mp ha
  obtain ⟨_,h₂,_,h₂',_⟩ := (mem_carriers (hν.shifted s)).mp hb
  exact center_injective hν ((hν.shifted s).same_two h₁').1 ((hν.shifted s).same_two h₂').1
    (h₁.trans h₂.symm) eq

theorem center_role (hν:Limit ν) (ha:hasTick (shift s ν) a)
    (i:Role) (hr:role (shift s ν) a i) : role ν (centerMap ν s a) i :=
  hν.same_role (center_spec hν ha).1 ((hν.coherent s (roleID i+6,[a])).mp hr)

theorem center_owns (hν:Limit ν) (ho:owns (shift s ν) a p) :
    owns ν (centerMap ν s a) (moveRef s p) :=
  hν.same_owns (center_spec hν (role_own (hν.shifted s) ho).1).1
    ((owns_move hν.coherent s a p).mp ho)

theorem center_ID (C:Core ν L M q) (hl:∀a,N a → L (moveRef s a)) (ha:N a) :
    ID L (centerMap ν s a) := by
  have ht : hasTick (shift s ν) a := (C.lim.coherent s (0,[a])).mpr (C.tick _ (hl _ ha))
  obtain ⟨hs,hc⟩ := center_spec C.lim ht
  exact ⟨C.stable hs (hl _ ha),hc⟩

theorem center_local (hν:Limit ν) (hl:∀a,N a↔L (moveRef s a))
    (hm:∀p,O p↔M (moveRef s p)) (hu:Route ν M b (moveRef s u)) :
    (∀a,localL (shift s ν) N O u a ↔ localL ν L M b (moveRef s a)) ∧
    (∀p,localM (shift s ν) O u p ↔ localM ν M b (moveRef s p)) := by
  have hop : ∀a,Route (shift s ν) O u a ↔ Route ν M b (moveRef s a) := by
    intro a
    rw [route_move hν.coherent s hm]
    exact ⟨fun h => hu.join h,fun h => (hu.flip hν).join h⟩
  constructor
  · intro a
    rw [localL,localL,hl,hop]
  intro p
  constructor
  · rintro ⟨hp,a,ho,hr⟩
    exact ⟨(hm p).mp hp,moveRef s a,(owns_move hν.coherent s a p).mp ho,(hop a).mp hr⟩
  rintro ⟨hp,a,ho,hr⟩
  refine ⟨(hm p).mpr hp,moveRef (-s) a,?_,?_⟩
  · rw [owns_move hν.coherent s,undo]
    exact ho
  rw [hop,undo]
  exact hr

theorem center_lists (C:Core ν L M q)
    (hl:∀a,N a → L (moveRef s a)) (hs:delta D s) :
    (A (shift s ν) N D).map (centerMap ν s) ⊆ A ν L (2*D) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact Finset.mem_toList.mpr (center_maps C hl hs (Finset.mem_toList.mp hb))

theorem center_ratio {d' q' K':ℕ}
    (H:Sample ν L M d q K) (J:Sample (shift s ν) N O d' q' K') :
    ∀ᶠ D:ℕ in atTop, (A (shift s ν) N D).length+(A ν L (2*D)).length ≤
      (1+K*2*CapEscape101.c d' q')*(A (shift s ν) N D).length := by
  filter_upwards [lower J,eventually_ge_atTop d] with D h hD
  have hu : (A ν L (2*D)).length ≤ K*(2*D) := by
    rw [A,Finset.length_toList]
    exact upper_inner H (by omega)
  exact joined_size h hu

variable [Nonempty ι] [DecidableEq ι] {v:Place F} {T U R:Matrix ι ι F}

theorem center_compare (C:Core ν L M q)
    (hl:∀a,N a → L (moveRef s a)) (hs:delta D s)
    (hn:∀a∈A (shift s ν) N D,X a≠0)
    (hr:(A (shift s ν) N D).length+(A ν L (2*D)).length ≤ g*(A (shift s ν) N D).length)
    (hR:R.det≠0)
    (hxy:∀a∈A (shift s ν) N D,∃z:F,z≠0 ∧ Y (centerMap ν s a)=z • (R *ᵥ X a))
    (hT:T.det≠0) (hU:U.det≠0)
    (hA:Good v (act T X) (carriers (shift s ν) N D) g)
    (hB:Good v (act U Y) (carriers ν L (2*D)) g) :
    Compatible v T (U*R) ∧
    ∀a∈A (shift s ν) N D,∀b∈A (shift s ν) N D,∀m:ℤ,
      Aligned v (act T X a) (act T X b) m ↔
      Aligned v (act U Y (centerMap ν s a)) (act U Y (centerMap ν s b)) m := by
  simp only [A,Finset.length_toList,Finset.mem_toList] at hn hr hxy ⊢
  have hm : FiniteMap X Y (centerMap ν s) R (carriers (shift s ν) N D) := ⟨hR,hxy⟩
  have hc := hm.compatible hT hU hn hA hB (center_maps C hl hs) (center_injOn C.lim) hr
  exact ⟨hc,fun _ ha _ hb m => hm.aligned hc hT hU hn ha hb m⟩

theorem center_equal (C:Core ν L M q)
    (hl:∀a,N a → L (moveRef s a)) (hs:delta D s)
    (hn:∀a∈A (shift s ν) N D,X a≠0)
    (hr:(A (shift s ν) N D).length+(A ν L (2*D)).length ≤ g*(A (shift s ν) N D).length)
    (hxy:∀a∈A (shift s ν) N D,Y (centerMap ν s a)=X a)
    (hT:T.det≠0) (hU:U.det≠0)
    (hA:Good v (act T X) (carriers (shift s ν) N D) g)
    (hB:Good v (act U Y) (carriers ν L (2*D)) g) :
    Compatible v T U := by
  simp only [A,Finset.length_toList,Finset.mem_toList] at hn hr hxy
  exact finite_equal hxy hT hU hn hA hB (center_maps C hl hs) (center_injOn C.lim) hr

theorem center_here (hν:Limit ν) {i:Role}
    (ha:CapCircuit101.Here (shift s ν) a p i) :
    CapCircuit101.Here ν (centerMap ν s a) (moveRef s p) i :=
  ⟨center_owns hν ha.1,center_role hν (role_own (hν.shifted s) ha.1).1 i ha.2⟩

theorem center_path (hν:Limit ν) (hm:∀p,O p → M (moveRef s p))
    {w:CapWord101.Word} {t:List Ref}
    (hp:CapCircuit101.Path (shift s ν) O a b w t) :
    CapCircuit101.Path ν M (centerMap ν s a) (centerMap ν s b) w (t.map (moveRef s)) := by
  induction w generalizing a t with
  | nil =>
    cases t with
    | cons => exact False.elim hp
    | nil => exact congrArg (centerMap ν s) hp
  | cons u w ih =>
    cases t with
    | nil => exact False.elim hp
    | cons p t =>
      obtain ⟨ho,ha,hi,hj,c,hc,h⟩ := hp
      exact ⟨hm _ ho,center_here hν ha,hi,hj,_,center_here hν hc,ih h⟩

theorem center_surj (C:Core ν L M q) (hl:∀a,N a ↔ L (moveRef s a)) (hb:ID L b) :
    ∃a,ID N a ∧ centerMap ν s a=b := by
  obtain ⟨c,hs,hc⟩ := reach C.lim (C.tick _ hb.1) s.1
  let a := moveRef (-s) c
  have he : moveRef s a=c := undo s c
  have ha : N a := (hl a).mpr (by rw [he];exact C.stable hs hb.1)
  have h₁ := (center_ID C (fun x => (hl x).mp) ha).2
  have h₂ : hasTick (shift s ν) a :=
    (C.lim.coherent s (0,[a])).mpr (C.tick _ ((hl a).mp ha))
  have h₃ := (center_spec C.lim h₂).1
  rw [he] at h₃
  have hzero : col a=0 := by
    change -s.1+col c=0
    omega
  exact ⟨a,⟨ha,hzero⟩,C.lim.same_column (C.lim.same_two (C.lim.same_trans hs h₃)).2.2
    (h₁.trans hb.2.symm)⟩

theorem center_bijective (C:Core ν L M q) (hl:∀a,N a ↔ L (moveRef s a)) :
    Set.BijOn (centerMap ν s) {a | ID N a} {b | ID L b} := by
  have ht : ∀a,N a → hasTick (shift s ν) a :=
    fun a ha => (C.lim.coherent s (0,[a])).mpr (C.tick _ ((hl a).mp ha))
  refine ⟨fun _ ha => center_ID C (fun x => (hl x).mp) ha.1,?_,fun _ => center_surj C hl⟩
  intro a ha b hb hh
  exact center_injective C.lim (ht _ ha.1) (ht _ hb.1) (ha.2.trans hb.2.symm) hh

end
end CapLattice101
