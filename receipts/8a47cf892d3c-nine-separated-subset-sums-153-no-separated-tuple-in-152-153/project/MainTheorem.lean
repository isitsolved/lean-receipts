import RootEnumFinal
import RootGraphFinal
import SignBlock0
import SignBlock1
import SignBlock2
import SignBlock3
import SignBlock4
import SignBlock5
import SignBlock6
import SignBlock7
import RankBlock0a
import RankBlock0b
import RankBlock0c
import RankBlock0d
import RankBlock1a
import RankBlock1b
import RankBlock1c
import RankBlock2
import RankBlock3
import RankBlock4
import RankBlock5
import RankBlock6

open Finset BigOperators

namespace SubsetSums153

/-! ### Main Theorem: `f_ℝ(9) ≥ 153` -/

private def allSignIds : List Nat :=
  (signTrees_0.map Prod.fst) ++ (signTrees_1.map Prod.fst) ++
  (signTrees_2.map Prod.fst) ++ (signTrees_3.map Prod.fst) ++
  (signTrees_4.map Prod.fst) ++ (signTrees_5.map Prod.fst) ++
  (signTrees_6.map Prod.fst) ++ (signTrees_7.map Prod.fst)

private theorem allSignIds_cover :
    (List.range profileList.size).all (fun i => allSignIds.contains i) = true := by
  decide +kernel

private lemma signBlock_refutes (T : SepTuple) (p : Fin 16 → Nat)
    (hp : profileValid T activeAdjFn p)
    (trees : List (Nat × SignTree))
    (hok : trees.all (fun (pIdx, t) => checkSignTree (selFromIdx profileList[pIdx]!) [] t) = true)
    (pIdx : Nat) (hmem : pIdx ∈ trees.map Prod.fst)
    (hmatch : ∀ c idx, (c, idx) ∈ profileList[pIdx]! → ∃ hc : c < 16, idx = p ⟨c, hc⟩) :
    False := by
  obtain ⟨⟨pIdx', t⟩, htmem, hpeq⟩ := List.mem_map.mp hmem
  dsimp only at hpeq; subst hpeq
  have hchk := List.all_eq_true.mp hok (pIdx', t) htmem
  dsimp only at hchk
  refine checkSignTree_sound T (selFromIdx profileList[pIdx']!) ?_ t [] (fun _ h => by simp at h) hchk
  intro c k J V hsel
  unfold selFromIdx at hsel
  obtain ⟨⟨c', i'⟩, hi_mem, heq⟩ := List.mem_map.mp hsel
  dsimp only at heq
  rcases heq with ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hc, rfl⟩ := hmatch c i' hi_mem
  have hpc := hp.1 ⟨c, hc⟩
  exact ⟨hpc.1, hpc.2.1, hpc.2.2.2⟩

private lemma all_profiles_refuted (T : SepTuple) (p : Fin 16 → Nat)
    (hp : profileValid T activeAdjFn p) :
    ∀ pIdx < profileList.size,
      (∀ c idx, (c, idx) ∈ profileList[pIdx]! → ∃ hc : c < 16, idx = p ⟨c, hc⟩) → False := by
  intro pIdx hlt hmatch
  have hcov := List.all_eq_true.mp allSignIds_cover pIdx (List.mem_range.mpr hlt)
  rw [List.contains_eq_mem, decide_eq_true_eq] at hcov
  unfold allSignIds at hcov
  simp only [List.mem_append] at hcov
  rcases hcov with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · exact signBlock_refutes T p hp signTrees_0 signBlock_0_ok pIdx h0 hmatch
  · exact signBlock_refutes T p hp signTrees_1 signBlock_1_ok pIdx h1 hmatch
  · exact signBlock_refutes T p hp signTrees_2 signBlock_2_ok pIdx h2 hmatch
  · exact signBlock_refutes T p hp signTrees_3 signBlock_3_ok pIdx h3 hmatch
  · exact signBlock_refutes T p hp signTrees_4 signBlock_4_ok pIdx h4 hmatch
  · exact signBlock_refutes T p hp signTrees_5 signBlock_5_ok pIdx h5 hmatch
  · exact signBlock_refutes T p hp signTrees_6 signBlock_6_ok pIdx h6 hmatch
  · exact signBlock_refutes T p hp signTrees_7 signBlock_7_ok pIdx h7 hmatch

private def allRootBranchIds : List Nat :=
  [15, 22] ++
  (rankBranches_2.map Prod.fst) ++ (rankBranches_3.map Prod.fst) ++
  (rankBranches_4.map Prod.fst) ++ (rankBranches_5.map Prod.fst) ++
  (rankBranches_6.map Prod.fst)

private theorem allRootBranchIds_cover :
    (List.range (rootStates[8]!).size).all (fun i =>
      !(Nat.testBit activeMask[8]! i) || allRootBranchIds.contains i) = true := by
  decide +kernel

private def subBranchIds_15 : List Nat :=
  (rankSubBranches_0a.map Prod.fst) ++ (rankSubBranches_0b.map Prod.fst) ++
  (rankSubBranches_0c.map Prod.fst) ++ (rankSubBranches_0d.map Prod.fst)

private def subBranchIds_22 : List Nat :=
  (rankSubBranches_1a.map Prod.fst) ++ (rankSubBranches_1b.map Prod.fst) ++
  (rankSubBranches_1c.map Prod.fst)

private theorem subBranchIds_15_cover :
    (List.range (rootStates[9]!).size).all (fun j =>
      !(Nat.testBit (activeMask[9]! &&& activeAdjFn 8 9 15) j) || subBranchIds_15.contains j) = true := by
  decide +kernel

private theorem subBranchIds_22_cover :
    (List.range (rootStates[9]!).size).all (fun j =>
      !(Nat.testBit (activeMask[9]! &&& activeAdjFn 8 9 22) j) || subBranchIds_22.contains j) = true := by
  decide +kernel

private lemma initRootDom_eq_2 : initRootDom_2 = (List.range 16).map (fun c => (c, activeMask[c]!)) := rfl
private lemma initRootDom_eq_0a : initRootDom_0a = initRootDom_2 := rfl
private lemma initRootDom_eq_0b : initRootDom_0b = initRootDom_2 := rfl
private lemma initRootDom_eq_0c : initRootDom_0c = initRootDom_2 := rfl
private lemma initRootDom_eq_0d : initRootDom_0d = initRootDom_2 := rfl
private lemma initRootDom_eq_1a : initRootDom_1a = initRootDom_2 := rfl
private lemma initRootDom_eq_1b : initRootDom_1b = initRootDom_2 := rfl
private lemma initRootDom_eq_1c : initRootDom_1c = initRootDom_2 := rfl
private lemma initRootDom_eq_3 : initRootDom_3 = initRootDom_2 := rfl
private lemma initRootDom_eq_4 : initRootDom_4 = initRootDom_2 := rfl
private lemma initRootDom_eq_5 : initRootDom_5 = initRootDom_2 := rfl
private lemma initRootDom_eq_6 : initRootDom_6 = initRootDom_2 := rfl

private lemma rankSubBlock_refutes (T : SepTuple) (p : Fin 16 → Nat)
    (hact : ∀ c : Fin 16, Nat.testBit activeMask[c.val]! (p c) = true)
    (hp : profileValid T activeAdjFn p)
    (st0 : Nat) (hst0 : p ⟨8, by omega⟩ = st0)
    (subBranches : List (Nat × RankTree))
    (hok : subBranches.all (fun (st1, t) =>
      let p0 := (rootStates[8]!)[st0]!
      let p1 := (rootStates[9]!)[st1]!
      let sel := [(9, Kcuts[9]!, p1.1, p1.2), (8, Kcuts[8]!, p0.1, p0.2)]
      let selIdx := [(9, st1), (8, st0)]
      let dom0 := filterDomAdj activeAdjFn 8 st0 (removeDom 8 initRootDom_2)
      let dom1 := filterDomAdj activeAdjFn 9 st1 (removeDom 9 dom0)
      checkRankTree activeAdjFn profileList sel selIdx dom1 t) = true)
    (hmem : p ⟨9, by omega⟩ ∈ subBranches.map Prod.fst) : False := by
  obtain ⟨⟨st1, t⟩, htmem, hpeq1⟩ := List.mem_map.mp hmem
  dsimp only at hpeq1
  have hchk := List.all_eq_true.mp hok (st1, t) htmem
  dsimp only at hchk
  have hmap_fil : ∀ (cIdx st : Nat) (d : List (Nat × Nat)),
      (filterDomAdj activeAdjFn cIdx st d).map Prod.fst = d.map Prod.fst := by
    intro cIdx st d; induction d with
    | nil => rfl
    | cons hd tl ih => rcases hd with ⟨c, m⟩; simp [filterDomAdj, ih]
  have hnd0 : domNodupKeys (removeDom 8 initRootDom_2) := by
    unfold domNodupKeys initRootDom_2; decide
  have hnd1 : domNodupKeys (filterDomAdj activeAdjFn 9 st1 (removeDom 9 (filterDomAdj activeAdjFn 8 st0 (removeDom 8 initRootDom_2)))) := by
    have hnd_f0 : domNodupKeys (filterDomAdj activeAdjFn 8 st0 (removeDom 8 initRootDom_2)) := by
      unfold domNodupKeys; rw [hmap_fil]; exact hnd0
    have hnd_r9 : domNodupKeys (removeDom 9 (filterDomAdj activeAdjFn 8 st0 (removeDom 8 initRootDom_2))) := by
      have hrem_sub : ∀ (d : List (Nat × Nat)), (d.map Prod.fst).Nodup → ((removeDom 9 d).map Prod.fst).Nodup := by
        intro d; induction d with
        | nil => intro h; exact h
        | cons hd tl ih =>
          rcases hd with ⟨c, m⟩; intro h
          simp only [List.map_cons, List.nodup_cons] at h
          simp only [removeDom]
          split_ifs
          · exact h.2
          · simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => h.1 ?_, ih h.2⟩
            obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hm
            have hmem_tl : (x, y) ∈ tl := by
              clear ih h hm; induction tl with
              | nil => simp [removeDom] at hxy
              | cons h2 t2 ih2 =>
                rcases h2 with ⟨c2, m2⟩; simp only [removeDom] at hxy
                split_ifs at hxy
                · exact List.Mem.tail _ hxy
                · rcases List.mem_cons.mp hxy with hh | ht
                  · rw [hh]; exact List.Mem.head _
                  · exact List.Mem.tail _ (ih2 ht)
            exact List.mem_map.mpr ⟨(x, y), hmem_tl, rfl⟩
      exact hrem_sub _ hnd_f0
    unfold domNodupKeys; rw [hmap_fil]; exact hnd_r9
  have hmatch : stateMatchesProfile p
      [(9, Kcuts[9]!, ((rootStates[9]!)[st1]!).1, ((rootStates[9]!)[st1]!).2),
       (8, Kcuts[8]!, ((rootStates[8]!)[st0]!).1, ((rootStates[8]!)[st0]!).2)]
      [(9, st1), (8, st0)]
      (filterDomAdj activeAdjFn 9 st1 (removeDom 9 (filterDomAdj activeAdjFn 8 st0 (removeDom 8 initRootDom_2)))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro c k J V hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨by omega, rfl, by rw [hpeq1], by rw [hpeq1]⟩
      · exact ⟨by omega, rfl, by rw [hst0], by rw [hst0]⟩
    · intro c idx hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by omega, hpeq1⟩
      · exact ⟨by omega, hst0.symm⟩
    · intro l mask hm
      have hfil : ∀ (cIdx st : Nat) (d : List (Nat × Nat)) (m : Nat),
          (l, m) ∈ filterDomAdj activeAdjFn cIdx st d →
          ∃ m0, (l, m0) ∈ d ∧ m = m0 &&& activeAdjFn cIdx l st := by
        intro cIdx st d; induction d with
        | nil => intro _ h; simp [filterDomAdj] at h
        | cons hd tl ih =>
          rcases hd with ⟨l', m'⟩; intro m h
          simp only [filterDomAdj, List.mem_cons] at h
          rcases h with hhd | htl
          · rcases hhd with ⟨rfl, rfl⟩; exact ⟨m', List.Mem.head _, rfl⟩
          · obtain ⟨m0, hm0, rfl⟩ := ih m htl; exact ⟨m0, List.Mem.tail _ hm0, rfl⟩
      obtain ⟨m1, hm1, rfl⟩ := hfil 9 st1 _ mask hm
      have hm1_in : (l, m1) ∈ filterDomAdj activeAdjFn 8 st0 (removeDom 8 initRootDom_2) ∧ l ≠ 9 := by
        have hrem_in : ∀ (d : List (Nat × Nat)), (d.map Prod.fst).Nodup → (l, m1) ∈ removeDom 9 d → (l, m1) ∈ d ∧ l ≠ 9 := by
          intro d; induction d with
          | nil => intro _ h; simp [removeDom] at h
          | cons hd tl ih =>
            rcases hd with ⟨c', m'⟩; intro hnd h
            simp only [List.map_cons, List.nodup_cons] at hnd
            simp only [removeDom] at h
            split_ifs at h with heq
            · have hc9 : c' = 9 := beq_iff_eq.mp heq
              refine ⟨List.Mem.tail _ h, fun hl9 => hnd.1 ?_⟩
              subst hc9; subst hl9; exact List.mem_map.mpr ⟨(9, m1), h, rfl⟩
            · rcases List.mem_cons.mp h with hhd | htl
              · rcases hhd with ⟨rfl, rfl⟩
                exact ⟨List.Mem.head _, fun hl9 => heq (beq_iff_eq.mpr hl9)⟩
              · obtain ⟨h1, h2⟩ := ih hnd.2 htl; exact ⟨List.Mem.tail _ h1, h2⟩
        exact hrem_in _ (by unfold domNodupKeys at hnd0; rw [hmap_fil]; exact hnd0) hm1
      obtain ⟨m0, hm0, rfl⟩ := hfil 8 st0 _ m1 hm1_in.1
      have hrem_mem : l < 16 ∧ l ≠ 8 ∧ m0 = activeMask[l]! := by
        have : ∀ x ∈ removeDom 8 initRootDom_2, x.1 < 16 ∧ x.1 ≠ 8 ∧ x.2 = activeMask[x.1]! := by
          unfold initRootDom_2; decide
        exact this (l, m0) hm0
      rcases hrem_mem with ⟨hl16, hlne8, rfl⟩
      have hne8 : (⟨8, by omega⟩ : Fin 16) ≠ ⟨l, hl16⟩ := fun h => hlne8 (congrArg Fin.val h).symm
      have hne9 : (⟨9, by omega⟩ : Fin 16) ≠ ⟨l, hl16⟩ := fun h => hm1_in.2 (congrArg Fin.val h).symm
      have hadj8 := hp.2 ⟨8, by omega⟩ ⟨l, hl16⟩ hne8
      have hadj9 := hp.2 ⟨9, by omega⟩ ⟨l, hl16⟩ hne9
      rw [hst0] at hadj8
      rw [← hpeq1] at hadj9
      refine ⟨hl16, ?_⟩
      rw [Nat.testBit_and, Nat.testBit_and, hact ⟨l, hl16⟩, hadj8, hadj9]; rfl
  exact checkRankTree_sound T activeAdjFn profileList p hp (all_profiles_refuted T p hp)
    t _ _ _ hnd1 hmatch hchk

private lemma rankBlock_refutes (T : SepTuple) (p : Fin 16 → Nat)
    (hact : ∀ c : Fin 16, Nat.testBit activeMask[c.val]! (p c) = true)
    (hp : profileValid T activeAdjFn p)
    (branches : List (Nat × RankTree))
    (hok : branches.all (fun (stIdx, t) =>
      let pair := (rootStates[8]!)[stIdx]!
      let sel := [(8, Kcuts[8]!, pair.1, pair.2)]
      let selIdx := [(8, stIdx)]
      let dom := filterDomAdj activeAdjFn 8 stIdx (removeDom 8 initRootDom_2)
      checkRankTree activeAdjFn profileList sel selIdx dom t) = true)
    (hmem : p ⟨8, by omega⟩ ∈ branches.map Prod.fst) : False := by
  obtain ⟨⟨stIdx, t⟩, htmem, hpeq⟩ := List.mem_map.mp hmem
  dsimp only at hpeq
  have hchk := List.all_eq_true.mp hok (stIdx, t) htmem
  dsimp only at hchk
  have hnd : domNodupKeys (filterDomAdj activeAdjFn 8 stIdx (removeDom 8 initRootDom_2)) := by
    have h1 : domNodupKeys (removeDom 8 initRootDom_2) := by
      unfold domNodupKeys initRootDom_2; decide
    have hmap : ∀ (d : List (Nat × Nat)), (filterDomAdj activeAdjFn 8 stIdx d).map Prod.fst = d.map Prod.fst := by
      intro d; induction d with
      | nil => rfl
      | cons hd tl ih => rcases hd with ⟨c, m⟩; simp [filterDomAdj, ih]
    unfold domNodupKeys; rw [hmap]; exact h1
  have hmatch : stateMatchesProfile p
      [(8, Kcuts[8]!, ((rootStates[8]!)[stIdx]!).1, ((rootStates[8]!)[stIdx]!).2)]
      [(8, stIdx)]
      (filterDomAdj activeAdjFn 8 stIdx (removeDom 8 initRootDom_2)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro c k J V hm
      rw [List.mem_singleton] at hm
      rcases hm with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨by omega, rfl, by rw [hpeq], by rw [hpeq]⟩
    · intro c idx hm
      rw [List.mem_singleton] at hm
      rcases hm with ⟨rfl, rfl⟩
      exact ⟨by omega, hpeq⟩
    · intro l mask hm
      have hfil : ∀ (d : List (Nat × Nat)), (l, mask) ∈ filterDomAdj activeAdjFn 8 stIdx d →
          ∃ m0, (l, m0) ∈ d ∧ mask = m0 &&& activeAdjFn 8 l stIdx := by
        intro d; induction d with
        | nil => intro h; simp [filterDomAdj] at h
        | cons hd tl ih =>
          rcases hd with ⟨l', m'⟩; intro h
          simp only [filterDomAdj, List.mem_cons] at h
          rcases h with hhd | htl
          · rcases hhd with ⟨rfl, rfl⟩; exact ⟨m', List.Mem.head _, rfl⟩
          · obtain ⟨m0, hm0, rfl⟩ := ih htl; exact ⟨m0, List.Mem.tail _ hm0, rfl⟩
      obtain ⟨m0, hm0, rfl⟩ := hfil _ hm
      have hrem_mem : l < 16 ∧ l ≠ 8 ∧ m0 = activeMask[l]! := by
        have hcheck : (l, m0) ∈ removeDom 8 initRootDom_2 → l < 16 ∧ l ≠ 8 ∧ m0 = activeMask[l]! := by
          have : ∀ x ∈ removeDom 8 initRootDom_2, x.1 < 16 ∧ x.1 ≠ 8 ∧ x.2 = activeMask[x.1]! := by
            unfold initRootDom_2; decide
          intro hx; exact this (l, m0) hx
        exact hcheck hm0
      rcases hrem_mem with ⟨hl16, hlne8, rfl⟩
      have hne : (⟨8, by omega⟩ : Fin 16) ≠ ⟨l, hl16⟩ := fun h => hlne8 (congrArg Fin.val h).symm
      have hadj := hp.2 ⟨8, by omega⟩ ⟨l, hl16⟩ hne
      rw [← hpeq] at hadj
      refine ⟨hl16, ?_⟩
      rw [Nat.testBit_and, hact ⟨l, hl16⟩, hadj]; rfl
  exact checkRankTree_sound T activeAdjFn profileList p hp (all_profiles_refuted T p hp)
    t _ _ _ hnd hmatch hchk

private theorem no_active_profile (T : SepTuple) (p : Fin 16 → Nat)
    (hact : ∀ c : Fin 16, Nat.testBit activeMask[c.val]! (p c) = true)
    (hp : profileValid T activeAdjFn p) : False := by
  have h8sz : p ⟨8, by omega⟩ < (rootStates[8]!).size := (hp.1 ⟨8, by omega⟩).2.2.1
  have h9sz : p ⟨9, by omega⟩ < (rootStates[9]!).size := (hp.1 ⟨9, by omega⟩).2.2.1
  have h8act : Nat.testBit activeMask[8]! (p ⟨8, by omega⟩) = true := hact ⟨8, by omega⟩
  have hcov := List.all_eq_true.mp allRootBranchIds_cover (p ⟨8, by omega⟩) (List.mem_range.mpr h8sz)
  rw [h8act] at hcov
  simp only [Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at hcov
  unfold allRootBranchIds at hcov
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcov
  rcases hcov with (((((h1522 | h2) | h3) | h4) | h5) | h6)
  · rcases h1522 with h15 | h22
    · have hadj := hp.2 ⟨8, by omega⟩ ⟨9, by omega⟩ (by intro h; injection h; omega)
      rw [h15] at hadj
      have hbit9 : Nat.testBit (activeMask[9]! &&& activeAdjFn 8 9 15) (p ⟨9, by omega⟩) = true := by
        rw [Nat.testBit_and, hact ⟨9, by omega⟩, hadj]; rfl
      have hcov15 := List.all_eq_true.mp subBranchIds_15_cover (p ⟨9, by omega⟩) (List.mem_range.mpr h9sz)
      rw [hbit9] at hcov15
      simp only [Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at hcov15
      unfold subBranchIds_15 at hcov15
      simp only [List.mem_append] at hcov15
      rcases hcov15 with ((ha | hb) | hc) | hd
      · exact rankSubBlock_refutes T p hact hp 15 h15 rankSubBranches_0a (initRootDom_eq_0a ▸ rankBlock_0a_ok) ha
      · exact rankSubBlock_refutes T p hact hp 15 h15 rankSubBranches_0b (initRootDom_eq_0b ▸ rankBlock_0b_ok) hb
      · exact rankSubBlock_refutes T p hact hp 15 h15 rankSubBranches_0c (initRootDom_eq_0c ▸ rankBlock_0c_ok) hc
      · exact rankSubBlock_refutes T p hact hp 15 h15 rankSubBranches_0d (initRootDom_eq_0d ▸ rankBlock_0d_ok) hd
    · have hadj := hp.2 ⟨8, by omega⟩ ⟨9, by omega⟩ (by intro h; injection h; omega)
      rw [h22] at hadj
      have hbit9 : Nat.testBit (activeMask[9]! &&& activeAdjFn 8 9 22) (p ⟨9, by omega⟩) = true := by
        rw [Nat.testBit_and, hact ⟨9, by omega⟩, hadj]; rfl
      have hcov22 := List.all_eq_true.mp subBranchIds_22_cover (p ⟨9, by omega⟩) (List.mem_range.mpr h9sz)
      rw [hbit9] at hcov22
      simp only [Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at hcov22
      unfold subBranchIds_22 at hcov22
      simp only [List.mem_append] at hcov22
      rcases hcov22 with (ha | hb) | hc
      · exact rankSubBlock_refutes T p hact hp 22 h22 rankSubBranches_1a (initRootDom_eq_1a ▸ rankBlock_1a_ok) ha
      · exact rankSubBlock_refutes T p hact hp 22 h22 rankSubBranches_1b (initRootDom_eq_1b ▸ rankBlock_1b_ok) hb
      · exact rankSubBlock_refutes T p hact hp 22 h22 rankSubBranches_1c (initRootDom_eq_1c ▸ rankBlock_1c_ok) hc
  · exact rankBlock_refutes T p hact hp rankBranches_2 rankBlock_2_ok h2
  · exact rankBlock_refutes T p hact hp rankBranches_3 (initRootDom_eq_3 ▸ rankBlock_3_ok) h3
  · exact rankBlock_refutes T p hact hp rankBranches_4 (initRootDom_eq_4 ▸ rankBlock_4_ok) h4
  · exact rankBlock_refutes T p hact hp rankBranches_5 (initRootDom_eq_5 ▸ rankBlock_5_ok) h5
  · exact rankBlock_refutes T p hact hp rankBranches_6 (initRootDom_eq_6 ▸ rankBlock_6_ok) h6

/-- Main theorem (interval exclusion `[152, 153)`):
    assuming the Borwein–Mossinghoff (2003) integer bound `f_ℤ(9) > 152`,
    every separated positive strictly increasing real 9-tuple with `152 ≤ x 8`
    must satisfy `153 ≤ x 8`. -/
theorem no_separated_tuple_in_152_153
    (hBM : ∀ a : Fin 9 → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ 152) →
      ∃ S T : Finset (Fin 9), S ≠ T ∧ S.sum a = T.sum a)
    (x : Fin 9 → ℝ)
    (hpos : ∀ i, 0 < x i)
    (hinc : StrictMono x)
    (hsep : ∀ S T : Finset (Fin 9), S ≠ T → |S.sum x - T.sum x| ≥ 1)
    (hlo : 152 ≤ x 8) :
    153 ≤ x 8 := by
  by_contra hlt
  push_neg at hlt
  let T : SepTuple := ⟨x, hpos, hinc, hsep, hlo, hlt⟩
  have hreal := root_cut_realized hBM T
  let p : Fin 16 → Nat := fun c => Classical.choose (hreal c)
  have hp : ∀ c : Fin 16, p c < (rootStates[c.val]!).size ∧
      realizes T Kcuts[c.val]! ((rootStates[c.val]!)[p c]!).1 ((rootStates[c.val]!)[p c]!).2 :=
    fun c => Classical.choose_spec (hreal c)
  obtain ⟨hact, hprof⟩ := root_active_profile T p hp
  exact no_active_profile T p hact hprof

/-- Corollary (`f_ℝ(9) ≥ 153`):
    combining `no_separated_tuple_in_152_153` with the Borwein–Mossinghoff integer bound
    and Schubr's bound `f_ℝ(9) ≥ 152`, every separated positive strictly increasing real 9-tuple
    satisfies `153 ≤ x 8`. -/
theorem f_R9_ge_153
    (hBM : ∀ a : Fin 9 → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ 152) →
      ∃ S T : Finset (Fin 9), S ≠ T ∧ S.sum a = T.sum a)
    (hSchubr : ∀ x : Fin 9 → ℝ, (∀ i, 0 < x i) → StrictMono x →
      (∀ S T : Finset (Fin 9), S ≠ T → |S.sum x - T.sum x| ≥ 1) → 152 ≤ x 8)
    (x : Fin 9 → ℝ)
    (hpos : ∀ i, 0 < x i)
    (hinc : StrictMono x)
    (hsep : ∀ S T : Finset (Fin 9), S ≠ T → |S.sum x - T.sum x| ≥ 1) :
    153 ≤ x 8 :=
  no_separated_tuple_in_152_153 hBM x hpos hinc hsep (hSchubr x hpos hinc hsep)

end SubsetSums153
