import B26.Reflection
import B26.Locked

/-! Disjoint pairs for an arbitrary complex two-form. The second factor
is transformed at the same time. No support condition is placed on it. -/
namespace B26.Fock
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def isolated (x : State ι) (i j : ι) := ∀ k, k ≠ j → ann i x {k} = 0

def separated (x : State ι) (s : Finset ι) :=
  ∀ l ∉ s, ∀ i ∈ s, ann l x {i} = 0

lemma row_swap (x : State ι) (i j : ι) : ann i x {j} = -ann j x {i} := by
  have h := congrFun (ann_anti j i x) ∅
  simpa [ann,phase,eq_neg_iff_add_eq_zero] using h

omit [Fintype ι] in
lemma row_continuous (i : ι) (t : Finset ι) :
    Continuous (fun w : State ι × State ι => ann i w.1 t) := by
  by_cases hi : i ∈ t
  · simp [ann,hi]; exact continuous_const
  · simp only [ann,if_neg hi]
    exact continuous_const.mul ((continuous_apply _).comp continuous_fst)

lemma isolate_row {x : State ι} {s : Finset ι} (hs : separated x s)
    {i j : ι} (hi : i ∈ s) (hij : i ≠ j)
    (h : ∀ k ∈ s, k ≠ i → k ≠ j → ∀ t : ℂ,
      ‖ann i (mirror (planeVec j k t) x) {j}‖ ≤ ‖ann i x {j}‖) :
    isolated x i j := by
  intro k hkj
  by_cases hk : k ∈ s
  · by_cases hki : k = i
    · subst k; simp [ann]
    apply max_plane (a := ann i x {j})
    intro t
    have e := h k hk hki hkj t
    rw [ann_mirror (by simp [planeVec,hij,Ne.symm hki] : planeVec j k t i = 0),
      mirror_entry (Ne.symm hkj)] at e
    exact e
  · rw [row_swap, hs k hk i hi,neg_zero]

lemma lock_pair {q : ℕ} {x y : State ι} (hx : Degree 2 x) (hy : Degree (q+1) y)
    (sx : sq x = 1) (sy : sq y = 1) {s : Finset ι} (hs : separated x s)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ∃ u v : State ι, Degree 2 u ∧ Degree (q+1) v ∧ sq u = 1 ∧ sq v = 1 ∧
      sq (wedge u v) = sq (wedge x y) ∧ (∀ l ∉ s, ann l u = ann l x) ∧
      isolated u i j ∧ isolated u j i := by
  let C := (unitForms ι 2 ×ˢ unitForms ι (q+1)) ∩
    {w : State ι × State ι | sq (wedge w.1 w.2) = sq (wedge x y)} ∩
    {w : State ι × State ι | ∀ l ∉ s, ann l w.1 = ann l x}
  have hc : IsCompact C := by
    apply IsCompact.inter_right
    · apply IsCompact.inter_right ((compact_forms (ι:=ι) 2).prod (compact_forms (q+1)))
      exact isClosed_eq (continuous_sq.comp continuous_product) continuous_const
    simp only [Set.ofPred_forall]
    apply isClosed_iInter; intro l
    apply isClosed_iInter; intro _
    exact isClosed_eq (continuous_pi (row_continuous l)) continuous_const
  obtain ⟨⟨u,v⟩,hw,hm⟩ := hc.exists_isMaxOn
    (show C.Nonempty from ⟨(x,y),⟨⟨⟨hx,sx⟩,⟨hy,sy⟩⟩,rfl⟩,fun _ _ => rfl⟩)
    (row_continuous i {j}).norm.continuousOn
  obtain ⟨⟨⟨⟨hu,su⟩,⟨hv,sv⟩⟩,hval⟩,hfix⟩ := hw
  change Degree 2 u at hu
  change Degree (q+1) v at hv
  have hsep : separated u s := by
    intro l hl a ha
    rw [show ann l u = ann l x from hfix l hl,hs l hl a ha]
  have best (a : ι) (ha : a ∈ s) (k : ι) (hk : k ∈ s) (t : ℂ) :
      ‖ann i (mirror (planeVec a k t) u) {j}‖ ≤ ‖ann i u {j}‖ := by
    let e := planeVec a k t
    apply (isMaxOn_iff.mp hm (mirror e u,mirror e v))
    refine ⟨⟨⟨⟨mirror_deg hu e,(mirror_sq e u).trans su⟩,
      ⟨mirror_deg hv e,(mirror_sq e v).trans sv⟩⟩,?_⟩,?_⟩
    · change sq (wedge (mirror e u) (mirror e v)) = _
      rw [mirror_wedge hu,mirror_sq]; exact hval
    · intro l hl
      have hla : l ≠ a := fun h => hl (h.symm ▸ ha)
      have hlk : l ≠ k := fun h => hl (h.symm ▸ hk)
      change ann l (mirror e u) = _
      rw [ann_mirror (by simp [e,planeVec,hla,hlk] : e l = 0),
        mirror_fix t (ann_deg hu l) (hsep l hl a ha) (hsep l hl k hk)]
      exact hfix l hl
  refine ⟨u,v,hu,hv,su,sv,hval,hfix,isolate_row hsep hi hij
    (fun k hk _ _ t => best j hj k hk t),isolate_row hsep hj hij.symm ?_⟩
  intro k hk _ _ t
  rw [row_swap _ j i,row_swap u j i,norm_neg,norm_neg]
  exact best i hi k hk t

/-- Each odd subset of a set of paired sites splits some isolated pair. -/
def pairedOn (x : State ι) (s : Finset ι) :=
  ∀ t ⊆ s, t.card % 2 = 1 → ∃ i ∈ t, ∃ j ∈ s, j ∉ t ∧ isolated x i j ∧ isolated x j i

omit [Fintype ι] in
lemma pairedOn_add {x : State ι} {i j : ι} {s : Finset ι} (hij : i ≠ j)
    (hi : i ∉ s) (hj : j ∉ s) (a : isolated x i j) (b : isolated x j i)
    (h : pairedOn x s) : pairedOn x (insert i (insert j s)) := by
  intro t ht ho
  have lift (u : Finset ι) (hu : u ⊆ s) (huo : u.card % 2 = 1)
      (hut : u ⊆ t) (htu : ∀ k ∈ s, k ∈ t → k ∈ u) :
      ∃ l ∈ t, ∃ k ∈ insert i (insert j s), k ∉ t ∧ isolated x l k ∧ isolated x k l := by
    obtain ⟨l,hl,k,hk,hn,ha,hb⟩ := h u hu huo
    exact ⟨l,hut hl,k,by simp [hk],fun e => hn (htu k hk e),ha,hb⟩
  by_cases ti : i ∈ t
  · by_cases tj : j ∈ t
    · have hh : ({i,j}:Finset ι) ⊆ t := insert_subset ti (singleton_subset_iff.mpr tj)
      apply lift (t \ {i,j}) _ _ sdiff_subset
      · intro k hk hkt
        exact mem_sdiff.mpr ⟨hkt,by
          simp only [mem_insert,mem_singleton]
          rintro (rfl|rfl) <;> contradiction⟩
      · intro k hk
        obtain ⟨hkt,hkn⟩ := mem_sdiff.mp hk
        simp only [mem_insert,mem_singleton,not_or] at hkn
        simpa [hkn.1,hkn.2] using ht hkt
      · have e := card_sdiff_add_card_eq_card hh
        rw [card_pair hij] at e; omega
    · exact ⟨i,ti,j,by simp,tj,a,b⟩
  · by_cases tj : j ∈ t
    · exact ⟨j,tj,i,by simp,ti,b,a⟩
    · refine lift t ?_ ho Subset.rfl (fun _ _ h => h)
      intro k hk
      have e := ht hk
      simp only [mem_insert] at e
      rcases e with rfl|rfl|he
      · contradiction
      · contradiction
      · exact he

/-- Keep the product norm and the two unit norms while successively
fixing two rows at a time. Previously fixed rows never move again. -/
theorem pair_coordinates {q : ℕ} {x y : State ι} (hx : Degree 2 x)
    (hy : Degree (q+1) y) (sx : sq x = 1) (sy : sq y = 1)
    {s : Finset ι} (hs : separated x s) {n : ℕ} (hn : s.card = 2*n) :
    ∃ u v : State ι, Degree 2 u ∧ Degree (q+1) v ∧ sq u = 1 ∧ sq v = 1 ∧
      sq (wedge u v) = sq (wedge x y) ∧ (∀ l ∉ s, ann l u = ann l x) ∧ pairedOn u s := by
  induction n generalizing x y s with
  | zero =>
    refine ⟨x,y,hx,hy,sx,sy,rfl,fun _ _ => rfl,?_⟩
    intro t ht ho
    have := card_le_card ht
    omega
  | succ n ih =>
    obtain ⟨i,j,t,hij,hi,hj,ht,rfl⟩ := separate (n:=n) (by omega : s.card = 2*n+2)
    obtain ⟨u,v,hu,hv,su,sv,he,hf,ai,aj⟩ :=
      lock_pair hx hy sx sy hs (show i ∈ insert i (insert j t) by simp) (by simp) hij
    have sep : separated u t := by
      intro l hl k hk
      by_cases li : l = i
      · subst l; exact ai k (by rintro rfl; contradiction)
      by_cases lj : l = j
      · subst l; exact aj k (by rintro rfl; contradiction)
      have hlt : l ∉ insert i (insert j t) := by simp [li,lj,hl]
      rw [hf l hlt,hs l hlt k (by simp [hk])]
    obtain ⟨u',v',hu',hv',su',sv',he',hf',hp⟩ := ih hu hv su sv sep ht
    refine ⟨u',v',hu',hv',su',sv',he'.trans he,?_,pairedOn_add hij hi hj ?_ ?_ hp⟩
    · intro l hl
      exact (hf' l (fun e => hl (by simp [e]))).trans (hf l hl)
    · intro k hk; rw [hf' i hi,ai k hk]
    · intro k hk; rw [hf' j hj,aj k hk]

end
end B26.Fock
