import CapBarrier101

/-!
# Exact finite futures on the physical quadtree

A sufficiently deep cell has only one occupied descendant at the next
level, or is empty. For the geometric-discount recurrence this gives
the exact continuation 3H for position and zero for angle. No infinite
sums or coordinate limits are needed.
-/
namespace CapFuture101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101

variable {H U T R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem centered_scalar {l : List H} {cs : List U} {g : U → List H}
    (hs : (cs.flatMap g).Perm l) (f : H → R) (x : R) :
    mass cs (fun b => cnt R (g b).length *
      ((mean (g b) f-mean l f)*(mean (g b) f-mean l f))) =
    mass cs (fun b => cnt R (g b).length*((mean (g b) f-x)*(mean (g b) f-x)))-
      cnt R l.length*((mean l f-x)*(mean l f-x)) := by
  have h₁ := perm_mass hs f
  rw [flat_mass] at h₁
  have he (b : U) : cnt R (g b).length*((mean (g b) f-x)*(mean (g b) f-x)) =
      cnt R (g b).length*(mean (g b) f*mean (g b) f)-
      2*x*mass (g b) f+cnt R (g b).length*(x*x) := by
    rw [← expand_mean]
    grind
  rw [scalar_split hs,mass_congr _ (g := fun b => cnt R (g b).length*(mean (g b) f*mean (g b) f)-
      2*x*mass (g b) f+cnt R (g b).length*(x*x)) (fun b _ => he b),
      mass_add,mass_sub,mass_mul,mass_mul_right,h₁,split_count hs]
  rw [← expand_mean l f]
  grind

theorem centered (S : Detector H T R) {l : List H} {cs : List U} {g : U → List H}
    (hs : (cs.flatMap g).Perm l) (r : List H) :
    charge S l cs g = mass cs (fun b => cnt R (g b).length*jump S r (g b))-
      cnt R l.length*jump S r l := by
  unfold charge jump
  simp only [← mass_mul]
  rw [swap_mass cs S.labels,swap_mass cs S.labels,← mass_sub]
  apply mass_congr
  intro t _
  have he (a : List H) (b : U) : cnt R (g b).length *
      (S.wt t*((mean (g b) (S.read t)-mean a (S.read t))*
        (mean (g b) (S.read t)-mean a (S.read t)))) =
      S.wt t*(cnt R (g b).length*((mean (g b) (S.read t)-mean a (S.read t))*
        (mean (g b) (S.read t)-mean a (S.read t)))) := by grind
  rw [mass_congr _ (fun b _ => he l b),mass_congr _ (fun b _ => he r b),
    mass_mul,centered_scalar hs _ (mean r (S.read t)),mass_mul]
  grind

def follow (u : Tag → R) (a : Tag) := mass (children a) u

def iter (base step : Tag → R) : Nat → Tag → R
  | 0 => base
  | n+1 => fun a => step a + (3/4)*follow (iter base step n) a

theorem quarter : (3/4:R)*4=3 := Field.div_mul_cancel (by grind)

theorem iter_value (base step : Tag → R) (n : Nat) (a : Tag) :
    4*iter base step (n+1) a = 4*step a+3*follow (iter base step n) a := by
  have he := congrArg (fun x => x*follow (iter base step n) a) (quarter (R := R))
  rw [iter]
  grind

theorem stable {base step : Tag → R} {N : Nat}
    (h : ∀ a : Tag, N ≤ a.2.length → 4*base a=4*step a+3*follow base a)
    (n : Nat) (a : Tag) (ha : N ≤ a.2.length+n) :
    iter base step n a=iter base step (n+1) a := by
  induction n generalizing a with
  | zero =>
    have h₁ := iter_value base step 0 a
    simp only [iter] at h₁
    have h₂ := h a ha
    rw [iter,iter,iter]
    grind
  | succ n ih =>
    have h₁ := iter_value base step n a
    have h₂ := iter_value base step (n+1) a
    have h₃ : follow (iter base step n) a=follow (iter base step (n+1)) a :=
      mass_congr _ (fun b hb => ih b (by rw [children_depth hb]; omega))
    grind

def Recurs (f step : Tag → R) :=
  ∀ a, 4*f a=4*step a+3*follow f a

theorem follow_recurs {base step : Tag → R} {N : Nat}
    (h : ∀ a : Tag, N ≤ a.2.length → 4*base a=4*step a+3*follow base a) :
    Recurs (iter base step N) step := by
  intro a
  have h₁ := iter_value base step N a
  have h₂ := stable h N a (by omega)
  grind

variable {h e scoreFn : Tag → R}

theorem pos_bound (hc : Conserved h) (n : Nat) (a : Tag) :
    let L := iter (fun b => 3*h b) (swing h) n
    0 ≤ L a ∧ L a ≤ 3*h a := by
  induction n generalizing a with
  | zero =>
    have := hc.1 a
    simp only [iter]
    grind
  | succ n ih =>
    let L := iter (fun b => 3*h b) (swing h) n
    have h₁ : 0 ≤ follow L a := mass_nonneg _ (fun b _ => (ih b).1)
    have h₂ : follow L a ≤ 3*h a := by
      have hh := mass_le (children a) (fun b _ => (ih b).2)
      rw [mass_mul,hc.2] at hh
      exact hh
    have h₃ := swing_bounds hc a
    have h₄ := iter_value (fun b => 3*h b) (swing h) n a
    change 0 ≤ iter _ _ (n+1) a ∧ iter _ _ (n+1) a ≤ 3*h a
    unfold L at h₁ h₂
    grind

structure Scores (h scoreFn e : Tag → R) : Prop where
  conserved : Conserved h
  nonneg : ∀ a, 0 ≤ e a
  pos : ∀ a, 0 ≤ scoreFn a
  upper : ∀ a, scoreFn a ≤ 54*h a
  split : ∀ a, e a=follow scoreFn a-scoreFn a

theorem ang_bound (hs : Scores h scoreFn e) (n : Nat) (a : Tag) :
    let G := iter (fun _ => 0) e n
    0 ≤ G a ∧ G a+scoreFn a ≤ 54*h a := by
  induction n generalizing a with
  | zero =>
    have := hs.upper a
    simp only [iter]
    grind
  | succ n ih =>
    let G := iter (fun _ => 0) e n
    have h₁ : 0 ≤ follow G a := mass_nonneg _ (fun b _ => (ih b).1)
    have h₂ : follow G a+follow scoreFn a ≤ 54*h a := by
      have hh := mass_le (children a) (fun b _ => (ih b).2)
      rw [mass_add,mass_mul,hs.conserved.2] at hh
      exact hh
    have h₃ := hs.split a
    have h₄ := hs.nonneg a
    have h₅ := iter_value (fun _ => 0) e n a
    change 0 ≤ iter _ _ (n+1) a ∧ iter _ _ (n+1) a+scoreFn a ≤ 54*h a
    unfold G at h₁ h₂
    grind

structure Futures (h e scoreFn L G : Tag → R) : Prop extends Scores h scoreFn e where
  posBound : ∀ a, 0 ≤ L a ∧ L a ≤ 3*h a
  angBound : ∀ a, 0 ≤ G a ∧ G a+scoreFn a ≤ 54*h a
  posRec : Recurs L (swing h)
  angRec : Recurs G e

variable {V I : Type} {η A : R} {D d m₀ : Nat} {v : View V I R η A D d m₀}
  (p : Prepared v)

noncomputable def counts (a : Tag) := cnt R (p.H a)

noncomputable def tileAtoms (a : Tag) := atTag p.J v.all v.pt a

noncomputable def tileScore (a : Tag) :=
  score (angular p.mesh η v.z) (tileAtoms p a)

noncomputable def offset (root a : Tag) :=
  counts p a*jump (angular p.mesh η v.z) (tileAtoms p root) (tileAtoms p a)

theorem counts_conserved : Conserved (counts p) :=
  ⟨fun _ => cnt_nonneg _,fun a => split_count (g := tileAtoms p)
    (partition p.gauge.pos a v.all v.pt)⟩

theorem actual_scores : Scores (counts p) (tileScore p) p.E :=
  ⟨counts_conserved p,fun a => cost_nonneg _ _ _ _ a,fun _ => score_nonneg _ _,
    fun _ => score_max _ _,fun a => variance _ (g := tileAtoms p)
      (partition p.gauge.pos a v.all v.pt)⟩

theorem offset_split (root a : Tag) :
    p.E a=follow (offset p root) a-offset p root a :=
  centered _ (g := tileAtoms p) (partition p.gauge.pos a v.all v.pt) (tileAtoms p root)

theorem offset_start (root : Tag) : offset p root root=0 := by
  rw [offset,jump_same]
  grind

theorem offset_nonneg (root a : Tag) : 0 ≤ offset p root a :=
  OrderedRing.mul_nonneg ((counts_conserved p).1 a) (jump_nonneg _ _ _)

theorem actual_futures (ha : Accumulates R) :
    ∃ L G, Futures (counts p) p.E (tileScore p) L G := by
  obtain ⟨N,hN⟩ := finite_support p.gauge.pos ha v.all v.pt
  have hc := counts_conserved p
  have hpos (a : Tag) (ha' : N ≤ a.2.length) :
      4*(3*counts p a) = 4*swing (counts p) a + 3*follow (fun b => 3*counts p b) a := by
    unfold follow
    rw [mass_mul,hc.2]
    by_cases hh : 0 < counts p a
    · have h₀ := hN a (by rw [mem_forestTags]; omega)
      rcases h₀ with h | ⟨b,hb,he,_⟩
      · have he : p.H a=0 := congrArg List.length h.1
        unfold counts at hh
        rw [he,cnt_zero] at hh
        grind
      · have hv : counts p b=counts p a := congrArg (fun l => cnt R (List.length l)) he
        have := swing_full hc hh hb hv
        grind
    · have h₁ := hc.1 a
      have h₂ := swing_zero hc (by grind : counts p a=0)
      grind
  have hang (a : Tag) (ha' : N ≤ a.2.length) :
      4*(0:R)=4*p.E a+3*follow (fun _ => (0:R)) a := by
    have hz : p.E a=0 := by
      apply charge_zero
      intro b hb
      rcases hN a (by rw [mem_forestTags]; omega) with h | ⟨c,_,he,hc'⟩
      · exact .inl (h.2 b hb)
      · by_cases h : b=c
        · exact .inr (h.symm ▸ he)
        · exact .inl (hc' b hb h)
    unfold follow
    rw [mass_zero,hz]
    grind
  exact ⟨_,_,actual_scores p,pos_bound hc N,ang_bound (actual_scores p) N,
    follow_recurs (base := fun b => 3*counts p b) hpos,
    follow_recurs (base := fun _ => (0:R)) hang⟩

theorem nest_trans {a b c : Tag} (h : Nest a b) (h' : Nest b c) : Nest a c :=
  ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem siblings {a b c z : Tag} (hb : b ∈ children a) (hc : c ∈ children a)
    (h : Nest b z) (h' : Nest c z) : b=c := by
  obtain ⟨h₁,_,h₂⟩ := h
  obtain ⟨h₃,_,h₄⟩ := h'
  exact Prod.ext (h₁.trans h₃.symm)
    (List.append_inj_left (h₂.trans h₄.symm) (by rw [children_depth hb,children_depth hc]))

theorem children_distinct {f : Tag → List Tag} (a : Tag)
    (hs : ∀ b, (f b).Nodup) (ht : ∀ b, ∀ c ∈ f b, Nest b c) :
    (a::(children a).flatMap f).Nodup := by
  rw [List.nodup_cons]
  constructor
  · intro hm
    obtain ⟨b,hb,hh⟩ := List.mem_flatMap.mp hm
    have h₁ := (ht b a hh).2.length_le
    rw [children_depth hb] at h₁
    omega
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    refine ⟨fun b _ => hs b,(children_nodup a).imp_of_mem ?_⟩
    intro b c hb hc hne x hx y hy he
    subst y
    exact hne (siblings hb hc (ht b x hx) (ht c x hy))

noncomputable def large (k : Nat) (a : Tag) :=
  choose (p.descendants a) (fun b => k ≤ p.H b)

noncomputable def high (k : Nat) (a : Tag) := mass (large p k a) p.E

theorem member {k : Nat} {a b : Tag} :
    b ∈ large p k a ↔ (b ∈ forestTags p.n ∧ Nest a b) ∧ k ≤ p.H b := by
  rw [large,Prepared.descendants,mem_choose,mem_choose]

theorem high_positive (k : Nat) (a : Tag) : 0 ≤ high p k a :=
  mass_nonneg _ (fun b _ => cost_nonneg _ _ _ _ b)

theorem high_split {k : Nat} {a : Tag} (ha : k ≤ p.H a) :
    p.E a+follow (high p k) a ≤ high p k a := by
  have hn (b : Tag) : (large p k b).Nodup :=
    ((forestTags_nodup p.n).sublist (sub_choose _ _)).sublist (sub_choose _ _)
  have he (b : Tag) (c : Tag) (hc : c ∈ large p k b) : Nest b c := ((member p).mp hc).1.2
  have hnd := children_distinct a hn he
  have heq : p.E a+follow (high p k) a =
      mass (a::(children a).flatMap (large p k)) p.E := by
    rw [mass_cons,flat_mass]
    rfl
  rw [heq]
  have hsubset : (children a).flatMap (large p k) ⊆ large p k a := by
    intro c hc
    obtain ⟨b,hb,hc'⟩ := List.mem_flatMap.mp hc
    obtain ⟨⟨hz,hbc⟩,hk⟩ := (member p).mp hc'
    exact (member p).mpr ⟨⟨hz,nest_trans (children_nest hb) hbc⟩,hk⟩
  by_cases h : a ∈ forestTags p.n
  · apply mass_inj _ _ id p.E (fun b => cost_nonneg _ _ _ _ b) hnd _ (fun _ _ _ _ he => he)
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (member p).mpr ⟨⟨h,rfl,[],by simp⟩,ha⟩
    · exact hsubset hb
  · have hz : p.E a=0 := p.outside _ h
    rw [mass_cons,hz]
    have h₁ := mass_inj _ (large p k a) id p.E (fun b => cost_nonneg _ _ _ _ b)
      (List.nodup_cons.mp hnd).2 (fun b hb => hsubset hb) (fun _ _ _ _ he => he)
    rw [show (0:R)+mass ((children a).flatMap (large p k)) p.E=mass ((children a).flatMap (large p k)) p.E by grind]
    exact h₁

def Expose (e f : R) : Prop :=
  ∀ {V I : Type} {η A : R} {D d m₀ : Nat} {v : View V I R η A D d m₀}
    (p : Prepared v) {L G : Tag → R}, Futures (counts p) p.E (tileScore p) L G →
    ∀ (k : Nat) (a : Tag), G a ≤ high p k a + e*counts p a + f*cnt R k

theorem expose_start : Expose (54:R) 54 := by
  intro V I η A D d m₀ v p L G hs k a
  have h₁ := hs.pos a
  have h₂ := (hs.angBound a).2
  have h₃ := high_positive p k a
  have h₄ := cnt_nonneg (R := R) k
  grind

theorem expose_next {e f t : R} (h : Expose e f) (hf : 54 ≤ f) (ht : 0 ≤ t)
    (ht' : 3*e ≤ 4*t) : Expose t (4*f) := by
  intro V I η A D d m₀ v p L G hs k a
  have h₀ := high_positive p k a
  have h₁ := hs.conserved.1 a
  have h₂ := OrderedRing.mul_nonneg ht h₁
  have h₃ := cnt_nonneg (R := R) k
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right hf h₃
  by_cases hx : k ≤ p.H a
  · have he := mass_le (children a) (fun b _ => h p hs k b)
    rw [mass_add,mass_add,mass_mul,hs.conserved.2,mass_four] at he
    have h₅ := high_split p hx
    have h₆ := hs.angRec a
    have h₇ := OrderedRing.mul_le_mul_of_nonneg_right ht' h₁
    have h₈ : 0 ≤ follow G a := mass_nonneg _ (fun b _ => (hs.angBound b).1)
    have h₉ : 0 ≤ follow (high p k) a := mass_nonneg _ (fun b _ => high_positive p k b)
    unfold follow at *
    grind
  · have h₅ : counts p a ≤ cnt R k := cnt_mono (by omega)
    have h₆ := (hs.angBound a).2
    have h₇ := hs.pos a
    grind

theorem expose_uniform (ha : Accumulates R) {b : R} (hb : 0 < b) :
    ∃ f : R, 54 ≤ f ∧ Expose b f := by
  have aux (n : Nat) : (∃ f : R, 54 ≤ f ∧ Expose b f) ∨
      ∃ e f : R, b < e ∧ 4*e+b*cnt R n ≤ 216 ∧ 54 ≤ f ∧ Expose e f := by
    induction n with
    | zero =>
      by_cases he : b < 54
      · exact .inr ⟨54,54,he,by rw [cnt_zero]; grind,by grind,expose_start⟩
      · exact .inl ⟨4*54,by grind,expose_next expose_start (by grind) (by grind) (by grind)⟩
    | succ n ih =>
      rcases ih with h | ⟨e,f,he,he',hf,h⟩
      · exact .inl h
      by_cases hbig : 3*e ≤ 4*b
      · exact .inl ⟨4*f,by grind,expose_next h hf (by grind) hbig⟩
      · have hh : 3*e/4*4=3*e := Field.div_mul_cancel (by grind)
        exact .inr ⟨3*e/4,4*f,by grind,by rw [cnt_succ]; grind,by grind,
          expose_next h hf (by grind) (by grind)⟩
  obtain ⟨n,hn⟩ := ha _ hb
  rw [← mul_cnt] at hn
  rcases aux (216*n) with h | ⟨e,_,he,he',_⟩
  · exact h
  · have hh : cnt R 216=216 := by
      have h₂ : cnt R 2=2 := by rw [cnt_succ,cnt_succ,cnt_zero]; grind
      have h₃ : cnt R 3=3 := by rw [cnt_succ,h₂]; grind
      rw [show 216=2*(3*(2*(3*(2*3)))) by decide]
      simp only [cnt_mul,h₂,h₃]
      grind
    rw [cnt_mul,hh] at he'
    grind

end CapFuture101

#print axioms CapFuture101.centered
#print axioms CapFuture101.follow_recurs
#print axioms CapFuture101.pos_bound
#print axioms CapFuture101.ang_bound
#print axioms CapFuture101.actual_scores
#print axioms CapFuture101.offset_split
#print axioms CapFuture101.actual_futures
#print axioms CapFuture101.children_distinct
#print axioms CapFuture101.high_split
#print axioms CapFuture101.expose_next
#print axioms CapFuture101.expose_uniform
