import CapEligible101
/-!
# Moving good local centers into a single global normalization

The local windows need only beat one half, not a bound depending on the
growth constant of the eventual host.  All extra strength is supplied
at the origin.  Thus sample-dependent upper growth constants cause no
loss in the positive-measure selection.
-/
namespace CapLattice101
open CapVal101 Matrix CapBits101 CapRef101 CapDensity101 CapCluster101
  CapChosen101 CapMajority101 CapQuad101 CapEscape101 CapAD101 CapEntry101 Filter
  CapFoot101 CapSquare101 CapRoutes101 CapChart101
noncomputable section
open Classical
variable {F ι α β:Type} [Field F] [Fintype ι]
  {ν:Code} {L M N O:Ref→Prop} {d D q K g c m p₀ l:ℕ} {P:ℕ→Place F→Prop}
  {s:Site} {a b p u:Ref} {v:Place F}
  {I:Finset α} {J:Finset β} {X:α→ι→F} {Y:β→ι→F} {e:α→β}
  {T U R:Matrix ι ι F} {z:Role→α} {w:Role→β}

theorem Good.restrict_half (h:Good v Y J g)
    (he:Set.MapsTo e I J) (hi:Set.InjOn e I) (hr:2*J.card≤g*I.card) :
    Good v (Y ∘ e) I 2 := by
  intro f hf
  have hh : (I.filter (inside v (Y ∘ e) f)).card≤(J.filter (inside v Y f)).card := by
    apply Finset.card_le_card_of_injOn e
    · intro i hii
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hii
      exact Finset.mem_filter.mpr ⟨he h₁,h₂⟩
    exact hi.mono (Finset.filter_subset _ _)
  have hlt := (Nat.mul_le_mul_left g hh).trans_lt (h f hf)
  have hle := (Nat.mul_lt_mul_of_pos_left hlt (by decide : 0<2)).trans_le hr
  rw [Nat.mul_left_comm] at hle
  exact Nat.lt_of_mul_lt_mul_left hle

variable [DecidableEq ι] [Nonempty ι]

theorem Clear.transfer (h:Clear v X I 2 z)
    (hm:FiniteMap X Y e R I) (hn:∀a∈I,X a≠0)
    (he:Set.MapsTo e I J) (hi:Set.InjOn e I)
    (hr:2*J.card≤g*I.card) (hU:U.det≠0) (hB:Good v (act U Y) J g)
    (hz:∀i,z i∈I) (hw:∀i,e (z i)=w i) :
    SplitFour v (act U Y) w := by
  obtain ⟨T,hT,hA,hs⟩ := h
  have hm' : FiniteMap X (Y ∘ e) id R I := ⟨hm.1,hm.2⟩
  have he' := Set.bijOn_id (I:Set α)
  have hB' : Good v (act U (Y ∘ e)) I 2 := hB.restrict_half he hi hr
  have hc := hm'.compatible hT hU hn hA hB' he'.mapsTo he'.injOn (by omega)
  intro i j hij
  rw [←hw i,←hw j]
  exact (not_congr (hm.aligned hc hT hU hn (hz i) (hz j) 1)).mp (hs i j hij)

variable {X Y:Ref→ι→F}

/-- One host mark witnessed by an inner subfamily of its host window.
The witnessing subset and the mark are fixed before varying the place. -/
def Centered (P:ℕ→Place F→Prop) (Y:Ref→ι→F) (ν:Code) (L M:Ref→Prop)
    (c D p₀:ℕ) (r:Ref) :=
  M r ∧ delta D r.1 ∧ ∃I:Finset Ref,I⊆carriers ν L (2*D) ∧ D≤c*I.card ∧
    (∀i,corner ν r i∈I) ∧ ∀l≥p₀,∀v,P l v → Clear v Y I 2 (corner ν r)

omit [Nonempty ι] in
theorem Eligible.centered (h:Eligible P X (shift s ν) N 2 c m p₀ p)
    (C:Core ν L M q) (hl:∀a,N a → L (moveRef s a))
    (hs:delta D s) (hD:m≤D) (hp:M (moveRef s p)) (hz:p.1=zero)
    (hn:∀a∈A (shift s ν) N D,X a≠0)
    (hm:FiniteMap X Y (centerMap ν s) R (carriers (shift s ν) N D)) :
    Centered P Y ν L M c D p₀ (moveRef s p) := by
  let I := carriers (shift s ν) N D
  let e := centerMap ν s
  let J := I.image e
  have hb : Set.BijOn e I J := by
    refine ⟨fun a ha => Finset.mem_image.mpr ⟨a,ha,rfl⟩,center_injOn C.lim,?_⟩
    intro b hbj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hbj
    exact ⟨a,ha,rfl⟩
  have hsub : J⊆carriers ν L (2*D) := by
    intro b hbj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hbj
    exact center_maps C hl hs ha
  obtain ⟨hlow,hz',hgood⟩ := h D hD
  simp only [A,Finset.length_toList,Finset.mem_toList] at hlow hz' hn
  have hs' : (moveRef s p).1=s := by simp [moveRef,plus,hz,CapBits101.zero]
  have ht : hasMark (shift s ν) p := (C.lim.coherent s (1,[p])).mpr (C.mark _ hp)
  have he : ∀i,e (corner (shift s ν) p i)=corner ν (moveRef s p) i :=
    center_corner C.lim ht
  refine ⟨hp,by rw [hs'];exact hs,J,hsub,?_,?_,?_⟩
  · rw [←card_eq_bij hb]
    exact hlow
  · intro i
    rw [←he i]
    exact hb.mapsTo (hz' i)
  intro l h₀ v hv
  exact (hm.clear_iff hb hn hz' he).mp (hgood l h₀ v hv)

omit [Nonempty ι] in
theorem Eligible.centered_actual (h:Eligible P (Y ∘ centerMap ν s) (shift s ν) N 2 c m p₀ p)
    (C:Core ν L M q) (hl:∀a,N a → L (moveRef s a))
    (hs:delta D s) (hD:m≤D) (hp:M (moveRef s p)) (hz:p.1=zero)
    (hn:∀a,ID L a → Y a≠0) :
    Centered P Y ν L M c D p₀ (moveRef s p) := by
  apply h.centered C hl hs hD hp hz _ (FiniteMap.equal (fun _ _ => rfl))
  intro a ha
  exact hn _ (center_ID C hl (A_mem (C.lim.shifted s) ha).1)

omit [Nonempty ι] in
theorem Centered.mem {r:Ref} (h:Centered P Y ν L M c D p₀ r)
    (C:Core ν L M q) : r∈CapCluster101.inner ν L M (2*D) := by
  obtain ⟨hr,hd,I,hs,_,hi,_⟩ := h
  exact C.mem_inner.mpr ⟨hr,delta_mono (by omega) hd,fun i => hs (hi i)⟩

/-- One normalization, shared by *all* witnessed centers. The support
condition does not refer to the choice of witness for each center. -/
theorem all_centers (H:Sample ν L M d q K) (hd:d≤2*D) (hl:p₀≤l) (hv:P l v)
    (hn:∀a,ID L a → Y a≠0) (hU:U.det≠0)
    (hB:Good v (act U Y) (carriers ν L (2*D)) (4*K*c)) :
    ∀r,Centered P Y ν L M c D p₀ r → SplitFour v (act U Y) (corner ν r) := by
  intro r hr
  obtain ⟨_,_,I,hI,hi,hz,hh⟩ := hr
  have hsmall : ∀a∈I,Y a≠0 :=
    fun a ha => hn a (A_mem H.core.lim (Finset.mem_toList.mpr (hI ha)))
  have hratio : 2*(carriers ν L (2*D)).card ≤ 4*K*c*I.card := by
    calc
      _ ≤ 2*(K*(2*D)) := Nat.mul_le_mul_left _ (upper_inner H hd)
      _ = 4*K*D := by ring
      _ ≤ 4*K*(c*I.card) := Nat.mul_le_mul_left _ hi
      _ = _ := by ring
  exact (hh l hl v hv).transfer (FiniteMap.equal (Y:=Y) (e:=id) (fun _ _ => rfl))
    hsmall (fun _ h => hI h) (Set.injOn_id _) hratio hU hB hz (fun _ => rfl)

theorem uniform_centers (H:Sample ν L M d q K) (hn:∀a,ID L a → Y a≠0)
    (hs:Supported F ν M Y)
    (hspan:Submodule.span F (Y '' {a | L a ∧ col a=0})=⊤)
    (few:Quiet ν L M d (SubTests Y)) (few':Joint ν L M d (ResidueTests P Y))
    (hp:∀l v,P l v → ∃a:F,a≠0 ∧ 0<v.ord a) (c p₀:ℕ) :
    ∃D₀ p₁:ℕ,∀D≥D₀,∀l≥p₁,∀v,P l v →
      ∃U:Matrix ι ι F,U.det≠0 ∧
        ∀r,Centered P Y ν L M c D p₀ r → SplitFour v (act U Y) (corner ν r) := by
  obtain ⟨D',p',h⟩ := uniform H hn hs hspan few few' hp (4*K*c)
  refine ⟨max D' d,max p' p₀,?_⟩
  intro D hd l hl v hv
  obtain ⟨U,hU,hB⟩ := (h (2*D) (by omega) l (by omega) v hv).exists_good
  exact ⟨U,hU,all_centers H (by omega) (le_of_max_le_right hl) hv hn hU hB⟩

end
end CapLattice101
