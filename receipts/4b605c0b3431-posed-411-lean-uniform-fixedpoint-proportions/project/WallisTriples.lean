import WallisTypes
import WallisConvolution
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

open Finset
namespace WallisGap

abbrev Disc (n m : ℕ) := {t : Triple n m // DisjointTriple t}

private def supp {n m : ℕ} (t : Triple n m) := insert t.2.2 (t.1.val ∪ t.2.1.val)

private theorem supp_card {n m : ℕ} (t : Disc n m) : (supp t.val).card = 2*m+1 := by
  obtain ⟨h,h₁,h₂⟩ := t.property
  have hm := t.val.1.property
  have hn := t.val.2.1.property
  have hu : t.val.2.2 ∉ t.val.1.val ∪ t.val.2.1.val := by simp [h₁,h₂]
  rw [supp, Finset.card_insert_of_notMem hu, card_union_of_disjoint h, hm, hn]
  omega

private theorem fullSupp {m : ℕ} (t : Disc (2*m+1) m) : supp t.val = univ :=
  Finset.eq_univ_of_card _ (by simpa using supp_card t)

private def transport {d n m : ℕ} (e : Fin d ↪o Fin n) (t : Triple d m) : Triple n m :=
  (⟨t.1.val.map e.toEmbedding, by simpa using t.1.property⟩,
   ⟨t.2.1.val.map e.toEmbedding, by simpa using t.2.1.property⟩, e t.2.2)

private theorem transport_disc {d n m : ℕ} (e : Fin d ↪o Fin n) (t : Triple d m) :
    DisjointTriple (transport e t) ↔ DisjointTriple t := by
  simp [DisjointTriple, transport, Finset.disjoint_map]

private theorem transport_rank {d n m : ℕ} (e : Fin d ↪o Fin n) (t : Triple d m) :
    MatchingRank (transport e t) ↔ MatchingRank t := by
  simp [MatchingRank, transport, Finset.filter_map, Function.comp_def]

private theorem transport_supp {d n m : ℕ} (e : Fin d ↪o Fin n) (t : Triple d m) :
    supp (transport e t) = (supp t).map e.toEmbedding := by
  simp [supp, transport, map_union]

private theorem transport_inj {d n m : ℕ} (e : Fin d ↪o Fin n) :
    Function.Injective (transport (m := m) e) := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩,u⟩ ⟨⟨c,hc⟩,⟨d,hd⟩,v⟩ h
  simpa [transport, Prod.mk.injEq, Subtype.mk.injEq] using h

private def supportLift {n m : ℕ} (x : SubsetOfSize n (2*m+1) × Disc (2*m+1) m) :
    Disc n m :=
  ⟨transport (x.1.val.orderEmbOfFin x.1.property) x.2.val,
    (transport_disc ..).mpr x.2.property⟩

private theorem recoverSupp {n m : ℕ} (C : SubsetOfSize n (2*m+1)) (t : Disc (2*m+1) m) :
    supp (supportLift (C,t)).val = C.val := by
  change supp (transport _ _) = _
  rw [transport_supp, fullSupp, map_orderEmbOfFin_univ]

private theorem lift_inj (n m : ℕ) : Function.Injective (@supportLift n m) := by
  rintro ⟨C,t⟩ ⟨D,s⟩ h
  have hCD : C = D := Subtype.ext <|
    (recoverSupp C t).symm.trans ((congrArg (fun x => supp (Subtype.val x)) h).trans (recoverSupp D s))
  subst D
  congr 1
  exact Subtype.ext (transport_inj (C.val.orderEmbOfFin C.property) (congrArg Subtype.val h))

private theorem realizes {α β : Type*} [DecidableEq β] [Fintype α]
    (e : α ↪ β) (s : Finset β) (h : s ⊆ univ.map e) :
    (univ.filter (fun i => e i ∈ s)).map e = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp ha).2
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp (h hx)
    exact mem_map.mpr ⟨a,by simp [hx],rfl⟩

private theorem lift_surj (n m : ℕ) : Function.Surjective (@supportLift n m) := by
  rintro ⟨t,ht⟩
  let C : SubsetOfSize n (2*m+1) := ⟨supp t,supp_card ⟨t,ht⟩⟩
  let e := C.val.orderEmbOfFin C.property
  have hall : univ.map e.toEmbedding = supp t := map_orderEmbOfFin_univ ..
  have ha : t.1.val ⊆ univ.map e.toEmbedding := by
    rw [hall]; exact fun x hx => mem_insert_of_mem (mem_union_left _ hx)
  have hb : t.2.1.val ⊆ univ.map e.toEmbedding := by
    rw [hall]; exact fun x hx => mem_insert_of_mem (mem_union_right _ hx)
  have hu : t.2.2 ∈ univ.map e.toEmbedding := by rw [hall]; exact mem_insert_self ..
  obtain ⟨u,_,hu⟩ := mem_map.mp hu
  have hA := realizes e.toEmbedding _ ha
  have hB := realizes e.toEmbedding _ hb
  let s : Triple (2*m+1) m :=
    (⟨_,by simpa using (congrArg Finset.card hA).trans t.1.property⟩,
     ⟨_,by simpa using (congrArg Finset.card hB).trans t.2.1.property⟩,u)
  have h : transport e s = t := by
    exact Prod.ext (Subtype.ext hA) (Prod.ext (Subtype.ext hB) hu)
  have hs : DisjointTriple s := (transport_disc e s).mp (h ▸ ht)
  exact ⟨(C,⟨s,hs⟩),Subtype.ext h⟩

private noncomputable def supportEquiv (n m : ℕ) :
    SubsetOfSize n (2*m+1) × Disc (2*m+1) m ≃ Disc n m :=
  Equiv.ofBijective supportLift ⟨lift_inj n m, lift_surj n m⟩

private def removeMark {m : ℕ} (w : MarkedWord m) : Triple (2*m+1) m :=
  (⟨w.2.val.map w.1.succAboveOrderEmb.toEmbedding, by simpa using w.2.property⟩,
   ⟨w.2.valᶜ.map w.1.succAboveOrderEmb.toEmbedding, by
     simp [Finset.card_compl, w.2.property]; omega⟩, w.1)

private theorem removeMark_disc {m : ℕ} (w : MarkedWord m) :
    DisjointTriple (removeMark w) := by
  simp [removeMark, DisjointTriple, disjoint_map, Finset.mem_map, Fin.succAbove_ne, disjoint_compl_right]

private def markedLift {m : ℕ} (w : MarkedWord m) : Disc (2*m+1) m :=
  ⟨removeMark w, removeMark_disc w⟩

private theorem markedLift_inj (m : ℕ) : Function.Injective (@markedLift m) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ h
  have huv : u = v := congrArg (fun x => x.val.2.2) h
  subst v
  have hAB : a.val.map u.succAboveOrderEmb.toEmbedding = b.val.map _ :=
    congrArg (fun x => x.val.1.val) h
  exact Prod.ext rfl (Subtype.ext (Finset.map_inj.mp hAB))

private theorem markedLift_surj (m : ℕ) : Function.Surjective (@markedLift m) := by
  rintro ⟨⟨A,B,u⟩,hd⟩
  obtain ⟨hab,hua,hub⟩ := hd
  let e := u.succAboveOrderEmb.toEmbedding
  have hImage : univ.map e = ({u} : Finset _)ᶜ := by
    ext x
    simp [e, mem_map, Fin.exists_succAbove_eq_iff]
  have ha : A.val ⊆ univ.map e := by
    rw [hImage]; intro x hx; simp only [mem_compl, mem_singleton]; exact fun h => hua (h ▸ hx)
  have hA := realizes e _ ha
  let w : BalancedWord m := ⟨_,by simpa using (congrArg Finset.card hA).trans A.property⟩
  have hB : w.valᶜ.map e = B.val := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_contra hn
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      have hiA : e i ∉ A.val := by rw [← hA]; simpa [w] using hi
      have hmem := fullSupp (m := m) ⟨(A,B,u),⟨hab,hua,hub⟩⟩
      have hx : e i ∈ supp (A,B,u) := hmem ▸ mem_univ _
      have hne : e i ≠ u := Fin.succAbove_ne u i
      simp only [supp,mem_insert,mem_union,hne,hiA,hn,or_self] at hx
    · simp [card_compl,w.property,B.property]; omega
  exact ⟨(u,w),Subtype.ext (Prod.ext (Subtype.ext hA) (Prod.ext (Subtype.ext hB) rfl))⟩

private noncomputable def markedEquiv (m : ℕ) : MarkedWord m ≃ Disc (2*m+1) m :=
  Equiv.ofBijective markedLift ⟨markedLift_inj m, markedLift_surj m⟩

private def pre {N : ℕ} (u : Fin (N+1)) (s : Finset (Fin N)) :=
  s.filter fun i => i.val < u.val

private theorem matching_mark {m : ℕ} (w : MarkedWord m) :
    MatchingRank (removeMark w) ↔ (pre w.1 w.2.val).card = (pre w.1 w.2.valᶜ).card := by
  have h (i : Fin (2*m)) : w.1.succAboveOrderEmb i < w.1 ↔ i.val < w.1.val :=
    Fin.succAbove_lt_iff_castSucc_lt w.1 i
  simp only [MatchingRank, removeMark, pre, Finset.filter_map, Function.comp_def,
    RelEmbedding.coe_toEmbedding, h, Finset.card_map]

private theorem all_pre {N : ℕ} (u : Fin (N+1)) : (pre u univ).card = u.val := by
  let e := Fin.castLEEmb (show u.val ≤ N by omega)
  have h : pre u univ = univ.map e := by
    ext i
    simp only [pre,mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro h; exact ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    · rintro ⟨j,rfl⟩; exact j.isLt
  simp [h,e]

private theorem pre_add_compl {N : ℕ} (u : Fin (N+1)) (s : Finset (Fin N)) :
    (pre u s).card + (pre u sᶜ).card = u.val := by
  have e₁ : pre u s = (pre u univ).filter (· ∈ s) := by ext; simp [pre,and_comm]
  have e₂ : pre u sᶜ = (pre u univ).filter (· ∉ s) := by ext; simp [pre,and_comm]
  rw [e₁,e₂, filter_card_add_filter_neg_card_eq_card, all_pre]

private theorem match_iff {m : ℕ} (w : MarkedWord m) :
    MatchingRank (removeMark w) ↔ 2 * (pre w.1 w.2.val).card = w.1.val := by
  rw [matching_mark]
  have h := pre_add_compl w.1 w.2.val
  omega

private def cutEquiv {a b N : ℕ} (h : a+b=N) : Fin a ⊕ Fin b ≃ Fin N :=
  finSumFinEquiv.trans (finCongr h)

private def join {a b N : ℕ} (h : a+b=N) (l : Finset (Fin a)) (r : Finset (Fin b)) :
    Finset (Fin N) := (l.disjSum r).map (cutEquiv h).toEmbedding

private theorem joinAll {a b N : ℕ} (h : a+b=N) (s : Finset (Fin N)) :
    ∃ l r, join h l r = s := by
  let e := cutEquiv h
  let z := e.finsetCongr.symm s
  refine ⟨z.toLeft,z.toRight,?_⟩
  rw [join, toLeft_disjSum_toRight]
  exact e.finsetCongr.apply_symm_apply s

private theorem join_inj {a b N : ℕ} (h : a+b=N) {l l' : Finset (Fin a)} {r r' : Finset (Fin b)}
    (he : join h l r = join h l' r') : l = l' ∧ r = r' :=
  disjSum_inj.mp (Finset.map_inj.mp he)

private theorem join_size {a b N : ℕ} (h : a+b=N) (l : Finset (Fin a)) (r : Finset (Fin b)) :
    (join h l r).card = l.card + r.card := by simp [join]

private theorem join_pre {a b N : ℕ} (h : a+b=N) (l : Finset (Fin a)) (r : Finset (Fin b)) :
    (pre (⟨a,by omega⟩ : Fin (N+1)) (join h l r)).card = l.card := by
  let e := cutEquiv h
  have H : (l.disjSum r).filter (fun x => (e x).val < a) = l.map Function.Embedding.inl := by
    ext x
    cases x with
    | inl i =>
      simp [e,cutEquiv,i.isLt]
    | inr j =>
      simp [e,cutEquiv]
  simp only [pre,join,filter_map,Function.comp_def]
  simpa [e] using congrArg Finset.card H

private def pieceWord {m : ℕ} (p : BalancedPieces m) : MarkedWord m :=
  (⟨2*p.1.val,by have := p.1.isLt; omega⟩, ⟨join (by have := p.1.isLt; omega) p.2.1.val p.2.2.val,
   by rw [join_size,p.2.1.property,p.2.2.property]; have := p.1.isLt; omega⟩)

private theorem piece_good {m : ℕ} (p : BalancedPieces m) :
    MatchingRank (removeMark (pieceWord p)) := by
  rw [match_iff]
  simp [pieceWord,join_pre,p.2.1.property]

private theorem piece_inj {m : ℕ} : Function.Injective (@pieceWord m) := by
  rintro ⟨j,L,R⟩ ⟨k,L',R'⟩ he
  have hj : 2*j.val = 2*k.val := congrArg (fun z => z.1.val) he
  have hjk : j = k := Fin.ext (by omega)
  subst k
  have he' := congrArg (fun z => z.2.val) he
  obtain ⟨hl,hr⟩ := join_inj _ he'
  congr 2 <;> apply Subtype.ext <;> assumption

private theorem piece_surj {m : ℕ} (w : MarkedWord m) (hw : MatchingRank (removeMark w)) :
    ∃ p : BalancedPieces m, pieceWord p = w := by
  obtain ⟨u,W⟩ := w
  have h := (match_iff (u,W)).mp hw
  let j : Fin (m+1) := ⟨(pre u W.val).card,by
    have hc : (pre u W.val).card ≤ W.val.card := Finset.card_le_card (filter_subset ..)
    have := W.property; omega⟩
  have hu : 2*j.val = u.val := h
  have hsum : 2*j.val + 2*(m-j.val) = 2*m := by have := j.isLt; omega
  obtain ⟨l,r,H⟩ := joinAll hsum W.val
  have hjl : l.card = j.val := by
    have hh := join_pre hsum l r
    rw [H] at hh
    have uc : (⟨2*j.val,by omega⟩ : Fin (2*m+1)) = u := Fin.ext hu
    rw [uc] at hh
    exact hh.symm
  have hr : r.card = m-j.val := by
    have hc := join_size hsum l r
    rw [H,W.property,hjl] at hc; omega
  exact ⟨⟨j,⟨l,hjl⟩,⟨r,hr⟩⟩, Prod.ext (Fin.ext hu) (Subtype.ext H)⟩

private abbrev Good (n m : ℕ) := {t : Triple n m // DisjointTriple t ∧ MatchingRank t}

private def goodLift {n m : ℕ} (x : SubsetOfSize n (2*m+1) × BalancedPieces m) : Good n m :=
  let d := supportLift (x.1,markedLift (pieceWord x.2))
  ⟨d.val,d.property,(transport_rank ..).mpr (piece_good x.2)⟩

private theorem goodLift_inj (n m : ℕ) : Function.Injective (@goodLift n m) := by
  rintro ⟨C,p⟩ ⟨D,q⟩ h
  have hd : supportLift (C, markedLift (pieceWord p)) = supportLift (D, markedLift (pieceWord q)) :=
    Subtype.ext (congrArg (fun z : Good n m => z.val) h)
  have h' := (lift_inj n m) hd
  have hC : C = D := congrArg (fun z : SubsetOfSize n (2*m+1) × Disc (2*m+1) m => z.1) h'
  have hW : markedLift (pieceWord p) = markedLift (pieceWord q) := congrArg Prod.snd h'
  exact Prod.ext hC (piece_inj (markedLift_inj _ hW))

private theorem goodLift_surj (n m : ℕ) : Function.Surjective (@goodLift n m) := by
  rintro ⟨t,ht,hr⟩
  obtain ⟨⟨C,s⟩,hs⟩ := lift_surj n m ⟨t,ht⟩
  obtain ⟨w,hw⟩ := markedLift_surj _ s
  subst s
  have he : transport (C.val.orderEmbOfFin C.property) (removeMark w) = t := congrArg Subtype.val hs
  have hrw : MatchingRank (removeMark w) := (transport_rank ..).mp (he ▸ hr)
  obtain ⟨p,hp⟩ := piece_surj w hrw
  subst w
  exact ⟨(C,p),Subtype.ext he⟩

/-- Among all disjoint triples of m-subsets and a marked position, the relative frequency
of equal ranks is independent of n. The identity is valid even when both counts vanish. -/
theorem disjointTripleRankCount (n m : ℕ) :
    (univ.filter fun t : Triple n m => DisjointTriple t ∧ MatchingRank t).card *
      ((2*m+1)*Nat.centralBinom m) =
    (univ.filter fun t : Triple n m => DisjointTriple t).card * 4^m := by
  let goodEquiv := Equiv.ofBijective (@goodLift n m) ⟨goodLift_inj n m,goodLift_surj n m⟩
  have hg := (Fintype.card_congr goodEquiv).symm
  have hd := (Fintype.card_congr (supportEquiv n m)).symm
  have hm := (Fintype.card_congr (markedEquiv m)).symm
  have hp : Fintype.card (BalancedPieces m) = 4^m := by
    simp only [BalancedPieces, Fintype.card_sigma,Fintype.card_prod,BalancedWord,
      Fintype.card_finset_len,Fintype.card_fin,← Nat.centralBinom_eq_two_mul_choose]
    rw [Fin.sum_univ_eq_sum_range (fun k => Nat.centralBinom k * Nat.centralBinom (m-k)),
      centralBinomialConvolution]
  simp only [Fintype.card_prod] at hd hg
  simp only [MarkedWord, BalancedWord, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_finset_len,← Nat.centralBinom_eq_two_mul_choose] at hm
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  change Fintype.card (Good n m) * _ = Fintype.card (Disc n m) * _
  rw [hg, hd, hm, hp]
  ring

/-- Odd Wallis integral with the normalization from Problem 1.6. -/
noncomputable def wallisValue (m : ℕ) : ℝ :=
  ∫ x in 0..Real.pi / 2, Real.sin x ^ (2*m+1)

theorem wallisValue_bounds (m : ℕ) : 0 ≤ wallisValue m ∧ wallisValue m ≤ 1 := by
  rw [wallisValue, oddWallisIntegral]
  have hc : (0:ℝ) < Nat.centralBinom m := by exact_mod_cast Nat.centralBinom_pos m
  have hD : (0:ℝ) < (2*(m:ℝ)+1) * Nat.centralBinom m := by positivity
  constructor
  · positivity
  · rw [div_le_one hD]
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_central_binom m

theorem disjointTripleRankCount_real (n m : ℕ) :
    ((univ.filter fun t : Triple n m => DisjointTriple t ∧ MatchingRank t).card : ℝ) =
      ((univ.filter fun t : Triple n m => DisjointTriple t).card : ℝ) * wallisValue m := by
  rw [wallisValue, oddWallisIntegral, ← mul_div_assoc]
  have hc : (0:ℝ) < Nat.centralBinom m := by exact_mod_cast Nat.centralBinom_pos m
  have hD : (0:ℝ) < (2*(m:ℝ)+1) * Nat.centralBinom m := by positivity
  apply (eq_div_iff hD.ne').mpr
  exact_mod_cast disjointTripleRankCount n m

#print axioms disjointTripleRankCount_real
end WallisGap
