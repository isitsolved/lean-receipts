import CapTape101

namespace CapTapeSupply101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101 CapWord101
  CapGermAlg101 CapChart101 CapDefects101 CapRoutes101 CapReturn101
  CapVal101 CapQuad101 CapViewAD101 CapChosen101 CapCircuit101 CapProtect101
  CapDetector101 CapAtlasAD101 CapWide101 CapGlobalGauge101 CapFieldSupply101
  CapTape101 Classical
variable {ν : Code} {a b c p : Ref} {L M : Ref → Prop} {q d D h m : ℕ}
  {V I : Type} {F : Series V I ℝ} {w : Word} {t : List Ref}
  {S : List (CapAD101.Quad Ref)} {s r : Site} {extra : ℕ → Tests I}

def Miss (q : ℕ) (f : Word × List Ref) (ν : Code) :=
  (∃ a, Path ν (Marks q ν) a a f.1 f.2) ∧ ¬seen ν f.1 f.2

theorem miss_meas (q : ℕ) (f : Word × List Ref) : Measurable (Miss q f) :=
  (Measurable.exists (fun a => path_meas q a a f.1 f.2)).and (seen_meas _ _).not

theorem miss_move (hν : Limit ν) (s : Site) (hb : Miss q (w,t) (shift s ν)) :
    Miss q (w,t.map (moveRef s)) ν := by
  obtain ⟨⟨a,ha⟩,hn⟩ := hb
  refine ⟨⟨_,path_move hν s ha⟩,?_⟩
  exact fun ⟨b,h⟩ => hn ⟨b,(flag_move hν.coherent w t b s).mpr h⟩

theorem quiet_of_no_miss (T : Model F (dual F extra) ν L M) (C : Core ν L M h)
    (hm : ∀ p,M p → Marks q ν p)
    (hn : ∀ f,¬Miss q f ν) (hs : ∀ e∈S,∃ p,M p ∧ E ν p=e) :
    Quiet T S := by
  intro a z s hw
  obtain ⟨w,t,hp,hz,-⟩ := walk_path T C hs hw
  rw [hz,read_alg T C _ _ (marked hp)]
  by_contra ht
  apply hn (w,t)
  exact ⟨⟨a,path_mono hm hp⟩,ht⟩

theorem erased (T : Model F (dual F extra) ν L M) (C : Core ν L M h)
    (hM : ∀ p, Marks q ν p → M p)
    (hq : Quiet T S) (hb : Miss q (w,t) ν) :
    ∃ p∈t,E ν p∉S := by
  by_contra! hx
  obtain ⟨⟨a,hp⟩,hn⟩ := hb
  have h := path_mono hM hp
  exact hn ((read_alg T C _ _ (marked h)).mp (hq (path_walk T C h hx)))

theorem charge_bound (H : Snapshot F (dual F extra) ν d q) (T : Model F (dual F extra) ν (Lines q ν) (Marks q ν))
    (hm : m+2≤D) (ht : ∀ p∈t,p.1∈square zero m)
    (hs : S.Sublist (edges q ν d D)) (hq : Quiet T S) :
    (centers (Miss q (w,t)) ν D).card ≤ t.length*((edges q ν d D).length-S.length) := by
  let X := centers (Miss q (w,t)) ν D
  let Y := (edges q ν d D).toFinset \ S.toFinset
  have C := core H
  have find (s : Site) (hs : s∈X) :
      ∃ p∈t, E ν (moveRef s p)∈Y ∧ hasMark ν (moveRef s p) := by
    obtain ⟨ha,hb⟩ := centers_mem.mp hs
    have hh := miss_move H.limit s hb
    obtain ⟨r,hr,he⟩ := erased T C (fun _ h => h) hq hh
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,hx⟩ := hh.1
    have hz := marked hx _ hr
    exact ⟨p,hp,Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (sits C H.d_large hm ha (ht _ hp) hz),
        fun he' => he (List.mem_toFinset.mp he')⟩,hz.1⟩
  have bound : X.card ≤ (t.toFinset ×ˢ Y).card := by
    let f : X → (t.toFinset ×ˢ Y) := fun s =>
      ⟨((find s.1 s.2).choose,E ν (moveRef s.1 (find s.1 s.2).choose)),
        Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (find s.1 s.2).choose_spec.1,
        (find s.1 s.2).choose_spec.2.1⟩⟩
    apply Finset.card_le_card_of_injective (f:=f)
    intro a b he
    have hp : (find a.1 a.2).choose=(find b.1 b.2).choose :=
      congrArg (fun z => z.val.1) he
    have hh : E ν (moveRef a.1 (find a.1 a.2).choose)=E ν (moveRef b.1 (find b.1 b.2).choose) :=
      congrArg (fun z => z.val.2) he
    rw [hp] at hh
    have ha := (find a.1 a.2).choose_spec.2.2
    rw [hp] at ha
    exact Subtype.ext (move_inj _ (CapQuad101.injective H.limit ha (find b.1 b.2).choose_spec.2.2 hh))
  have sub : S.toFinset ⊆ (edges q ν d D).toFinset :=
    fun _ h => List.mem_toFinset.mpr (hs.subset (List.mem_toFinset.mp h))
  have nd : (edges q ν d D).Nodup := quad_nodup C
  rw [Finset.card_product,Finset.card_sdiff_of_subset sub,List.toFinset_card_of_nodup nd,
    List.toFinset_card_of_nodup (hs.nodup nd)] at bound
  exact bound.trans (Nat.mul_le_mul_right _ (List.toFinset_card_le _))
theorem impossible (H : Snapshot F (dual F extra) ν d q) (T : Model F (dual F extra) ν (Lines q ν) (Marks q ν))
    (cut : Deletes T) (hr : Returns (Miss q (w,t)) ν) : False := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨m,hm⟩ := radius t
  obtain ⟨b,hb⟩ := H.line_bound
  let c := r*t.length
  let u := b*CapRobust101.scale d
  let N := u*u*c+1
  obtain ⟨n₀,hd⟩ := cut N N (by unfold N;omega) (by unfold N;omega)
  obtain ⟨n,hl,hn⟩ := (hr.and_eventually (eventually_ge_atTop (m+2+d+c*(n₀*n₀)))).exists
  let D : ℕ := 2^n
  have hv : n<D := Nat.lt_two_pow_self
  have hk : m+2≤D := by omega
  have hk' : d≤D := by omega
  have hu : c*(n₀*n₀)<D := by omega
  let W := zone q ν d D
  let R := edges q ν d D
  have hg := CapAtlasAD101.window T (core H) (CapRobust101.scale d * D)
  have hw : W.length ≤ u*D := by
    unfold W zone B A u
    rw [Finset.length_toList,Nat.mul_assoc]
    exact hb _ (hk'.trans (scale_bound d D))
  have hy : R.length≤W.length*W.length := count_marks hg.1
  have hh (A : List (CapAD101.Quad Ref)) (hs : A.Sublist R) (hq : Quiet T A) :
      D*D≤c*(R.length-A.length) := by
    unfold c
    rw [Nat.mul_assoc]
    exact hl.trans (Nat.mul_le_mul_left r (charge_bound (w:=w) H T hk hm hs hq))
  have hf : D*D≤c*R.length := by simpa using hh [] (List.nil_sublist _) (blank T)
  have hm' := CapEvery101.enough W.length R.length D c u n₀ hu hy hw hf
  obtain ⟨A,hs,h₁,h₂⟩ := hd W R hm'.1 hg.1 hm'.2 hg.2.2
  exact (not_lt_of_ge h₁) (CapEvery101.det W.length R.length A.length D c u (by omega) hy hw (hh A hs h₂))


def Complete (ν : Code) (q : ℕ) := ∀ f,¬Miss q f ν

def Supply (F : Series V I ℝ) (extra : ℕ → Tests I) (d q : ℕ) :=
  ∀ {ι : Type} [Countable ι] (P : ι → Code → Prop), (∀ i, Measurable (P i)) →
    ∃ ν, Snapshot F (dual F extra) ν d q ∧ Complete ν q ∧ ∀ i, P i ν → Returns (P i) ν

theorem clean_shift (hν : Limit ν) (hc : Complete ν q) (s : Site) :
    Complete (shift s ν) q :=
  fun _ h => hc _ (miss_move hν s h)

theorem assemble (h : Repeated F (dual F extra) d q) (hc : CapEvery101.Arithmetic) :
    Supply F extra d q := by
  intro ι c P hm
  let test : (Word × List Ref) ⊕ ι → Code → Prop := Sum.elim (Miss q) P
  have ht : ∀ i,Measurable (test i) := by
    rintro (f|i)
    · exact miss_meas _ _
    exact hm _
  obtain ⟨ν,H,hr⟩ := h test ht
  obtain ⟨T⟩ := global_model H
  refine ⟨ν,H,?_,fun i => hr (.inr i)⟩
  rintro ⟨w,t⟩ hb
  exact impossible H T (deletes T (hc T.K T.finite)) (hr (.inl (w,t)) hb)


theorem from_large (hn : CapRank101.PositiveRoots ℝ) (ha : Accumulates ℝ)
    (hc : CapOrder101.Complete ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : CapSupply101.Original V I ℝ, n ≤ o.s.length ∧
      δ*(cnt ℝ o.s.length*cnt ℝ o.s.length) ≤ cnt ℝ o.lines.length)
    (curves : Curves) (aff : Affine) :
    ∃ (F : Series V I ℝ) (d : ℕ), ∀ extra : ℕ → Tests I,∃ q,Supply F extra d q := by
  obtain ⟨F⟩ := series hn ha hc hδ hδ' large
  obtain ⟨d,hr⟩ := repeated ha F
  refine ⟨F,d,?_⟩
  intro extra
  obtain ⟨q,h⟩ := hr (dual F extra)
  exact ⟨q,assemble h (arithmetic curves aff)⟩

theorem loops (_H : Snapshot F (dual F extra) ν d q) (hc : Complete ν q)
    {s : ℕ} (C : Core ν L M s) (hm : ∀ p,M p → Marks q ν p)
    (T : Model F (dual F extra) ν L M) : Loops T :=
  fun _ h => quiet_of_no_miss T C hm hc h

end
end CapTapeSupply101

#print axioms CapTapeSupply101.miss_meas
#print axioms CapTapeSupply101.miss_move
#print axioms CapTapeSupply101.quiet_of_no_miss
#print axioms CapTapeSupply101.erased
#print axioms CapTapeSupply101.charge_bound
#print axioms CapTapeSupply101.impossible
#print axioms CapTapeSupply101.assemble
#print axioms CapTapeSupply101.from_large
#print axioms CapTapeSupply101.loops
