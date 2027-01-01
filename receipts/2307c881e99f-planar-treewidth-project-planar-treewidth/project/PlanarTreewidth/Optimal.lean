import PlanarTreewidth.Part33

/-!
# Outputting an optimal decomposition and checking the encoding conventions
-/
namespace PlanarVerification
open OMA.S_b2_tcs_0771 Turing


-- Check the complete statement without using Planar.Target as the result.
open scoped Classical in
theorem literal :
    ∃ (M : Machine) (C k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
      (∀ x : List Bool, (M.atClock C k x).state = none) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsPlanar G →
        ∃ w : ℤ, IsLeast (widths G) w ∧
          Writes (M.atClock C k (encode G)) (signedBinary w) :=
  Planar.planar_treewidth

theorem encoded {m n} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : encode G = encode H) :
    (⟨n,G⟩ : Planar.Input.Instance) = ⟨m,H⟩ :=
  Option.some.inj ((Planar.Input.decode_encode G).symm.trans
    ((congrArg Planar.Input.decode h).trans (Planar.Input.decode_encode H)))

theorem cell (s : List Bool) (n : ℕ) : (bitTape s).nth n = s[n]? := by
  rw [bitTape,Tape.mk₁,Tape.mk₂,Tape.mk'_nth_nat,ListBlank.nth_mk,
    List.getI_eq_getElem?_getD,List.getElem?_map]
  cases s[n]? <;> rfl

theorem unique {M : Machine} {c : Config M} {x y : List Bool}
    (hx : Writes c x) (hy : Writes c y) : x = y := by
  apply List.ext_getElem?
  intro i
  have he := (hx (i - c.outputPos)).symm.trans (hy (i - c.outputPos))
  rwa [show c.outputPos + (i - c.outputPos) = (i : ℤ) by omega,cell,cell] at he

theorem bits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hn ih => rw [Nat.bits_append_bit n b hn,List.foldr_cons,ih]

theorem signed_injective : Function.Injective signedBinary := by
  intro a b h
  have ha (z : ℤ) : (signedBinary z).tail.reverse.foldr Nat.bit 0 = z.natAbs := by
    by_cases hz : z = 0
    · subst z
      rfl
    simp [signedBinary,hz,bits]
  have hm : a.natAbs = b.natAbs := by rw [← ha a,← ha b,h]
  have hs : (a < 0 ↔ b < 0) := by
    have := (List.cons.inj h).1
    simpa using Bool.eq_iff_iff.mp this
  omega

theorem exact_result :
    ∃ (M : Machine) (C k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
      (∀ x : List Bool, (M.atClock C k x).state = none) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (d : DecidableRel G.Adj), IsPlanar G →
        ∀ w : ℤ, Writes (M.atClock C k (@encode n G d)) (signedBinary w) ↔
          IsLeast (widths G) w := by
  obtain ⟨M,C,k,hC,hk,halt,correct⟩ := literal
  refine ⟨M,C,k,hC,hk,halt,?_⟩
  intro n G d hG w
  rw [Subsingleton.elim d (fun a b => Classical.propDecidable (G.Adj a b))]
  obtain ⟨z,hz,hw⟩ := correct n G hG
  exact ⟨fun h => signed_injective (unique hw h) ▸ hz, fun h => hz.unique h ▸ hw⟩


-- Nonvacuous promises, including the sign change and an actual edge.
theorem planar_edgeless (n : ℕ) : IsPlanar (⊥ : SimpleGraph (Fin n)) := by
  let p := fun i : Fin n => ((i.val : ℝ), (0 : ℝ))
  have no (e : Edge (⊥ : SimpleGraph (Fin n))) : False := e.property.2
  exact ⟨p,fun _ _ h => Fin.ext (Nat.cast_injective (congrArg Prod.fst h)),
    fun e => (no e).elim,fun e => (no e).elim,fun e => (no e).elim,fun e => (no e).elim⟩

abbrev K2 := (⊤ : SimpleGraph (Fin 2))

theorem planar_pair : IsPlanar K2 := by
  let p := fun i : Fin 2 => ((i.val : ℝ), (0 : ℝ))
  have ends (e : Edge K2) : e.val = (0,1) := by
    have := e.property.1
    exact Prod.ext (by change _ = (0 : Fin 2); omega) (by change _ = (1 : Fin 2); omega)
  let line (e : Edge K2) : Path (p e.val.1) (p e.val.2) :=
    ⟨⟨fun s => ((s : ℝ),0), continuous_subtype_val.prodMk continuous_const⟩,
      by simp [p,ends], by simp [p,ends]⟩
  refine ⟨p,fun _ _ h => Fin.ext (Nat.cast_injective (congrArg Prod.fst h)),line,
    fun _ _ _ h => Subtype.ext (congrArg Prod.fst h),?_,?_⟩
  · rintro e s h0 h1 ⟨i,hi⟩
    have he : (i.val : ℝ) = s := congrArg Prod.fst hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · exact h0 (Subtype.ext (by simpa using he.symm))
    exact h1 (Subtype.ext (by simpa using he.symm))
  exact fun e f h => (h (Subtype.ext ((ends e).trans (ends f).symm))).elim

theorem width_pair : IsLeast (widths K2) 1 := by
  refine ⟨by simpa using Planar.card_sub_one_mem_widths K2,?_⟩
  intro w hw
  obtain ⟨D,rfl⟩ := Planar.mem_widths_iff.mp hw
  obtain ⟨t,h0,h1⟩ := D.edge_mem (show K2.Adj 0 1 from by decide)
  have he : ({0,1} : Finset (Fin 2)) ⊆ D.bag t :=
    Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h1⟩
  have hh := (Finset.card_le_card he).trans (D.card_le_maxBagCard t)
  rw [Finset.card_pair (by decide : (0 : Fin 2) ≠ 1)] at hh
  omega

theorem smoke :
    ∃ (M : Machine) (C k : ℕ),
      Writes (M.atClock C k [false]) [true,true] ∧
      Writes (M.atClock C k [true,false]) [false,false] ∧
      Writes (M.atClock C k [true,true,false,true]) [false,true] := by
  obtain ⟨M,C,k,_,_,_,hw⟩ := exact_result
  refine ⟨M,C,k,?_,?_,?_⟩
  · have h := (hw 0 ⊥ inferInstance (planar_edgeless 0) (-1)).mpr
      (by simp)
    rw [show signedBinary (-1) = [true,true] by simp [signedBinary,Nat.one_bits]] at h
    exact h
  · have h0 : IsLeast (widths (⊥ : SimpleGraph (Fin 1))) 0 :=
      ⟨by simpa using Planar.card_sub_one_mem_widths (⊥ : SimpleGraph (Fin 1)),
       fun _ h => Planar.nonneg_of_mem_widths (by decide) h⟩
    exact (hw 1 ⊥ inferInstance (planar_edgeless 1) 0).mpr h0
  have h := (hw 2 K2 inferInstance planar_pair 1).mpr width_pair
  rw [show signedBinary 1 = [false,true] by simp [signedBinary,Nat.one_bits]] at h
  exact h


-- The public theorem asks for the width only. Verify separately that
-- one can also recover the manuscript's optimal decomposition.
open Planar Planar.Stack
open scoped Classical

theorem witnessedQueries :
    Solves Query.word (fun q => q.input.graph) Query.capacity := by
  have tight : Request.Tight 5999 Request.Robust := by
    intro X x r W hr hw active hs
    have ha := hr.trans (Request.parts.reindex r)
    obtain ⟨p⟩ := PlaneCase.build (n := fun i => (r i).order) (G := fun i => (r i).graph)
      (K := fun i => (r i).capacity) (W := W) ha.fst ha.snd hw (fun i => (active i).1) hs
      (fun i => (active i).2.2) (fun i => (r i).input.gridded)
    exact p.solve (fun q hb => q.certify hb PlaneCase.solveSteps PlaneCall.solveGains)
  have hr := Request.HasRule.solve
    (Request.Upgrade.resilient_rule (limit := 5999) (Request.Tight.upgrade tight))
  exact hr.after (fun q : Query =>
    ⟨⟨q.input.n, q.input.graph, Drawing.gridded_of_drawing q.input.planar⟩, q.capacity⟩)
    (Can.refl Query.word)

theorem width_and_decomposition :
    ∃ (M : Machine) (C k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
      (∀ x : List Bool, (M.atClock C k x).state = none) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsPlanar G →
        ∃ (w : ℤ) (L : Diagram (Fin n)), IsLeast (widths G) w ∧
          L.Valid G Finset.univ (w+1).toNat ∧
          Writes (M.atClock C k (encode G)) (pair (signedBinary w) L.code) := by
  have hd : CapacityDecision := witnessedQueries.decides.bit (fun q => q.answer_iff_bags)
  let q := fun g : PlaneInput => (⟨g,g.optimum,g.optimum_le⟩ : Query)
  obtain ⟨a,ha⟩ := witnessedQueries.after q ((Can.refl PlaneInput.word).pair hd.optimize)
  have he (g : PlaneInput) := (q g).answer_iff_bags.mp
    ((q g).answer_iff.mpr (le_refl g.optimum))
  have hs := Can.signed_of_succ (w := fun g : PlaneInput => signedTreewidth g.graph)
    (fun g => (signedTreewidth_bounds g.graph).1) hd.optimize
  obtain ⟨M,C,k,hC,hk,halt,hw⟩ := (hs.pair ha.tail).compile
  refine ⟨M,C,k,hC,hk,halt,?_⟩
  intro n G hG
  let g : PlaneInput := ⟨n,G,hG⟩
  exact ⟨_,(a g).tree,isLeast_widths G,(a g).valid ((a g).iff.mpr (he g)),hw g⟩


theorem diagram_injective (n : ℕ) : Function.Injective (@Diagram.code n) := by
  have hn : Function.Injective (@Diagram.nodeCode n) := by
    intro x y h
    obtain ⟨hl,hr⟩ := pair_injective h
    exact Prod.ext hl (setCode_injective hr)
  have he : Function.Injective Diagram.linkCode := by
    intro x y h
    obtain ⟨hl,hr⟩ := pair_injective h
    exact Prod.ext hl hr
  rintro ⟨N,E⟩ ⟨N',E'⟩ h
  obtain ⟨hl,hr⟩ := pair_injective h
  have : N = N' := Pack.injective hn hl
  have : E = E' := Pack.injective he hr
  congr

end PlanarVerification
