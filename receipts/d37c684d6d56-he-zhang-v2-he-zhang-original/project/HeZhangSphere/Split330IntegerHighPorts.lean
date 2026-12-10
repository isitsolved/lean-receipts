import HeZhangSphere.Branch330IntegerAugment
import HeZhangSphere.BondCircuit

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped BigOperators

variable {n : ℕ} {G : Map n} {P Q : Bipartition G}
variable {r q : Face G} {f : Fin n → ℚ} {m : ℕ}

private theorem crosses_iff {s : Face G → Bool} (e : Edge G) :
    BondEdge s e ↔ s (tail Q e) ≠ s (head Q e) := by
  unfold BondEdge tail head
  cases Q.part (src G e) <;> simp [ne_comm]

private theorem across_flow (orient : Q = P ∨ Q = reverseMainOrientation P)
    (g : Fin n → ℚ) (s : Face G → Bool) :
    (∑ e : Edge G, if s (tail Q e) = true ∧ s (head Q e) = false then load P g e else 0) =
    ∑ e : Edge G, if s (tail Q e) = false ∧ s (head Q e) = true then load P g e else 0 := by
  classical
  have total (endpoint : Edge G → Face G) :
      (∑ a : Face G, if s a then ∑ e : Edge G, if endpoint e = a then load P g e else 0 else 0) =
      ∑ e : Edge G, if s (endpoint e) then load P g e else 0 := by
    trans ∑ a : Face G, ∑ e : Edge G,
        if endpoint e = a then (if s a then load P g e else 0) else 0
    · apply Finset.sum_congr rfl
      intro a _
      cases h : s a <;> simp [h]
    · rw [Finset.sum_comm]
      simp
  have faceBalance (a : Face G) :
      (∑ e : Edge G, if tail Q e = a then load P g e else 0) =
      ∑ e : Edge G, if head Q e = a then load P g e else 0 := by
    rcases orient with same|rev
    · rw [same]; exact gradient_conserves P g a
    · rw [rev]; simpa using (gradient_conserves P g a).symm
  have bal := congrArg (fun w : Face G → ℚ => ∑ a : Face G, if s a then w a else 0)
    (funext faceBalance)
  dsimp only at bal
  rw [total,total] at bal
  apply sub_eq_zero.mp
  rw [←Finset.sum_sub_distrib]
  apply Eq.trans _ (sub_eq_zero.mpr bal)
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases ht : s (tail Q e) <;> cases hh : s (head Q e) <;> simp [ht,hh]

private theorem section_straddles (bin : Binary P f)
    (integral : ∀ v, ∃ k : ℕ, f v = k) {e : Edge G} {h : ℕ} (pos : 0 < h) :
    0 < load P (integerSection f h) e →
      (f (src G e) = (h - 1 : ℕ) ∧ f (dst G e) = h) ∨
      (f (src G e) = h ∧ f (dst G e) = (h - 1 : ℕ)) := by
  have pair (x y : Fin n) (gap : f x-f y = 0 ∨ f x-f y = 1)
      (hit : 0 < integerSection f h x - integerSection f h y) :
      f x = h ∧ f y = (h-1 : ℕ) := by
    by_cases hx : (h : ℚ) ≤ f x <;> by_cases hy : (h : ℚ) ≤ f y
    · simp [integerSection,indicator,hx,hy] at hit
    · obtain ⟨u,hu⟩ := integral x
      obtain ⟨v,hv⟩ := integral y
      simp only [hu,hv] at hx hy gap
      have uv : (u : ℚ) - v ≤ 1 := by rcases gap with g|g <;> linarith
      have le : u ≤ v+1 := by exact_mod_cast (show (u : ℚ) ≤ (v : ℚ)+1 by linarith)
      have hU : h ≤ u := by exact_mod_cast hx
      have vH : v < h := by exact_mod_cast (lt_of_not_ge hy)
      exact ⟨hu.trans (by congr 1; omega),hv.trans (by congr 1; omega)⟩
    · norm_num [integerSection,indicator,hx,hy] at hit
    · simp [integerSection,indicator,hx,hy] at hit
  intro hit
  cases c : P.part (src G e)
  · exact .inr (pair _ _ (by simpa [load,c] using bin e) (by simpa [load,c] using hit))
  · exact .inl (pair _ _ (by simpa [load,c] using bin e) (by simpa [load,c] using hit)).symm

private theorem section_of_support (bin : Binary P f)
    (integral : ∀ v, ∃ k : ℕ, f v = k) {e : Edge G} (mem : e ∈ supp P f) :
    ∃ h : ℕ, 0 < h ∧ 0 < load P (integerSection f h) e := by
  have gap := (bin e).resolve_left (ne_of_gt (Finset.mem_filter.mp mem).2)
  cases c : P.part (src G e)
  · obtain ⟨u,hu⟩ := integral (src G e)
    have d : f (dst G e) < (u : ℚ) := by simp [load,c] at gap; linarith
    obtain ⟨v,hv⟩ := integral (dst G e)
    have lt : v < u := by rw [hv] at d; exact_mod_cast d
    exact ⟨u,by omega,by simp [load,c,integerSection,indicator,hu,not_le.mpr d]⟩
  · obtain ⟨u,hu⟩ := integral (dst G e)
    have d : f (src G e) < (u : ℚ) := by simp [load,c] at gap; linarith
    obtain ⟨v,hv⟩ := integral (src G e)
    have lt : v < u := by rw [hv] at d; exact_mod_cast d
    exact ⟨u,by omega,by simp [load,c,integerSection,indicator,hu,not_le.mpr d]⟩

/-- A missed bond that breaks closure of the repaired support crosses
exactly two supported edges. Both belong to the section of its unique
outgoing removed port, and the second crosses in the opposite direction. -/
theorem IntegerBackbone.missed_ports
    (p : IntegerBackbone Q (supp P f) r q m)
    (orient : Q = P ∨ Q = reverseMainOrientation P) (bin : Binary P f)
    (integral : ∀ v, ∃ k : ℕ, f v = k)
    (sections : ∀ i, 0 < load P (integerSection f (i.val+1)) (p.removed i))
    {s : Face G → Bool} (closed : ∀ e ∈ p.edgeSet, s (tail Q e) = true → s (head Q e) = true)
    {i : Fin m} (outT : s (tail Q (p.removed i)) = true)
    (outH : s (head Q (p.removed i)) = false) :
    ∃ d : Edge G, d ≠ p.removed i ∧
      s (tail Q d) = false ∧ s (head Q d) = true ∧
      0 < load P (integerSection f (i.val+1)) d ∧
      ∀ e : Edge G, BondEdge s e ∧ e ∈ supp P f ↔ e = p.removed i ∨ e = d := by
  classical
  let a := p.removed i
  have unique (e : Edge G) (mem : e ∈ supp P f)
      (ht : s (tail Q e) = true) (hh : s (head Q e) = false) : e = a := by
    by_cases cut : e ∈ Finset.univ.image p.removed
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp cut
      rw [p.unique_crossing s closed ht hh outT outH]
    · have kept : e ∈ p.edgeSet :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mem,cut⟩))
      exact (Bool.false_ne_true (hh.symm.trans (closed e kept ht))).elim
  have flow (h : ℕ) := across_flow orient (integerSection f h) s
  have secBin (h : ℕ) : Binary P (integerSection f h) := by
    simpa [integerSection] using (indicator_subsupport_of_binary P bin (h : ℤ)).1
  let inbound (h : ℕ) : Finset (Edge G) := Finset.univ.filter (fun e =>
    s (tail Q e) = false ∧ s (head Q e) = true ∧ 0 < load P (integerSection f h) e)
  have inCount (h : ℕ) : (∑ e : Edge G,
      if s (tail Q e) = false ∧ s (head Q e) = true then load P (integerSection f h) e else 0) =
      ((inbound h).card : ℚ) := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    rcases secBin h e with hp|hp <;> simp [hp,and_assoc]
  have outCount (h : ℕ) : (∑ e : Edge G,
      if s (tail Q e) = true ∧ s (head Q e) = false then load P (integerSection f h) e else 0) =
      load P (integerSection f h) a := by
    rw [Finset.sum_eq_single a]
    · simp [a,outT,outH]
    · intro e _ ne
      rcases secBin h e with hp|hp
      · simp [hp]
      · by_cases hs : s (tail Q e) = true ∧ s (head Q e) = false
        · exact (ne (unique e (integer_section_retains P bin (by rw [hp]; norm_num)) hs.1 hs.2)).elim
        · simp [hs]
    · simp
  have count (h : ℕ) : ((inbound h).card : ℚ) = load P (integerSection f h) a :=
    (inCount h).symm.trans ((flow h).symm.trans (outCount h))
  have one : (inbound (i.val+1)).card = 1 := by
    have lp := (secBin (i.val+1) a).resolve_left (ne_of_gt (sections i))
    exact_mod_cast (count (i.val+1)).trans lp
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp one
  have hit : d ∈ inbound (i.val+1) := by rw [hd]; simp
  obtain ⟨_,dt,dh,dLoad⟩ := Finset.mem_filter.mp hit
  refine ⟨d,fun eq => Bool.false_ne_true (dt.symm.trans (eq.symm ▸ outT)),dt,dh,dLoad,fun e => ?_⟩
  constructor
  · rintro ⟨cross,mem⟩
    have hc := (crosses_iff (Q := Q) e).mp cross
    cases ht : s (tail Q e) <;> cases hh : s (head Q e) <;> try simp [ht,hh] at hc
    · right
      obtain ⟨h,_,hit⟩ := section_of_support bin integral mem
      have he : e ∈ inbound h := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,hh,hit⟩
      have ah : 0 < load P (integerSection f h) a := by
        rw [←count h]
        exact_mod_cast Finset.card_pos.mpr ⟨e,he⟩
      have eq := integer_section_levels P bin ah (sections i)
      rw [eq,hd] at he
      exact Finset.mem_singleton.mp he
    · exact .inl (unique e mem ht hh)
  · rintro (rfl|rfl)
    · exact ⟨(crosses_iff (Q := Q) a).mpr (by simp [a,outT,outH]),p.removed_mem i⟩
    · exact ⟨(crosses_iff (Q := Q) e).mpr (by simp [dt,dh]),integer_section_retains P bin dLoad⟩

/-- All boundary vertices of the missed bond have one of the two
repaired values at its crossed section. -/
theorem IntegerBackbone.missed_port_levels
    (p : IntegerBackbone Q (supp P f) r q m)
    (orient : Q = P ∨ Q = reverseMainOrientation P) (bin : Binary P f)
    (integral : ∀ v, ∃ k : ℕ, f v = k)
    (sections : ∀ i, 0 < load P (integerSection f (i.val+1)) (p.removed i))
    {s : Face G → Bool} (closed : ∀ e ∈ p.edgeSet, s (tail Q e) = true → s (head Q e) = true)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin m} (outT : s (tail Q (p.removed i)) = true)
    (outH : s (head Q (p.removed i)) = false) :
    ∀ e : Edge G, BondEdge s e →
      (f (src G e) = i.val ∨ f (src G e) = (i.val+1 : ℕ)) ∧
      (f (dst G e) = i.val ∨ f (dst G e) = (i.val+1 : ℕ)) := by
  classical
  obtain ⟨d,_,_,_,hit,ports⟩ := p.missed_ports orient bin integral sections closed outT outH
  let Good (v : Fin n) := f v = i.val ∨ f v = (i.val+1 : ℕ)
  have ofSection {e : Edge G} (he : 0 < load P (integerSection f (i.val+1)) e) :
      Good (src G e) ∧ Good (dst G e) := by
    have ends := section_straddles bin integral (Nat.succ_pos i.val) he
    rcases ends with h|h
    · exact ⟨.inl h.1,.inr h.2⟩
    · exact ⟨.inr h.1,.inl h.2⟩
  have same {e : Edge G} (cross : BondEdge s e) : Good (src G e) ↔ Good (dst G e) := by
    by_cases mem : e ∈ supp P f
    · have he : 0 < load P (integerSection f (i.val+1)) e :=
        ((ports e).mp ⟨cross,mem⟩).elim (fun eq => eq.symm ▸ sections i) (fun eq => eq.symm ▸ hit)
      exact ⟨fun _ => (ofSection he).2,fun _ => (ofSection he).1⟩
    have zero : load P f e = 0 := (bin e).resolve_right (fun h =>
      mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [h]⟩))
    have flat : f (src G e) = f (dst G e) := by
      cases c : P.part (src G e) <;> simp [load,c] at zero <;> linarith
    simp [Good,flat]
  have along {v : Fin n} (walk : Reach (BoundaryAdjacent s) [] (src G (p.removed i)) v) :
      Good v := by
    induction walk with
    | start _ => exact (ofSection (sections i)).1
    | step _ adj _ ih =>
      obtain ⟨e,cut,⟨es,ed⟩|⟨es,ed⟩⟩ := adj
      · exact ed ▸ (same cut).mp (es.symm ▸ ih)
      · exact es ▸ (same cut).mpr (ed.symm ▸ ih)
  intro e cross
  have source : BondEdge s (p.removed i) :=
    (crosses_iff (Q := Q) _).mpr (by simp [outT,outH])
  obtain ⟨a,b⟩ := bond_boundary_connected s ct cf source e cross
  exact ⟨along a,along b⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerBackbone.missed_ports

#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerBackbone.missed_port_levels
