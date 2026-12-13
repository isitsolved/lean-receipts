import CapDivisor101

namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α ι ω : Type} [Field F]
   {v : ω → Place F} {P : List ω} {x y t : F} {L : Nat}

/-- We need a height defined also on zero coefficients. The place
axioms intentionally impose no order at zero. -/
def debt (w : Place F) (x : F) := if x=0 then 0 else pole w x

def sizeH (d : Divisors v) (x : F) := mass (d.supp x) (fun w => debt (v w) x)

theorem sizeH_nz (d : Divisors v) (hx : x ≠ 0) : sizeH d x = scalarHeight d x := by
  simp only [sizeH,debt,if_neg hx,scalarHeight,height]

@[simp] theorem sizeH_zero (d : Divisors v) : sizeH d 0 = 0 := by
  exact mass_zero fun _ _ => by simp [debt]

@[simp] theorem sizeH_one (d : Divisors v) : sizeH d 1 = 0 := by
  exact mass_zero fun w _ => by simp [debt,pole,(v w).one]

theorem debt_at (w : Place F) (x : F) : At w x (-(debt w x:Int)) := by
  by_cases h : x=0
  · exact Or.inl h
  · exact Or.inr (by simp only [debt,if_neg h,pole]; omega)

theorem debt_of_at (w : Place F) (x : F) {n : Nat} (h : At w x (-(n:Int))) :
    debt w x ≤ n := by
  by_cases hz : x=0
  · simp [debt,hz]
  · have ht := h.resolve_left hz
    simp only [debt,if_neg hz,pole]
    omega

theorem debt_le (d : Divisors v) (np : P.Nodup) (x : F) :
    mass P (fun w => debt (v w) x) ≤ sizeH d x := by
  apply Int.ofNat_le.mp
  unfold sizeH
  rw [mass_cast,mass_cast]
  apply zcompare np (d.nd x)
  · intro w _ hw
    by_cases hx : x=0
    · simp [hx,debt]
    · simp [debt,hx,pole,d.off x hx w hw]
  · intro _ _ _
    omega

theorem credit_le (d : Divisors v) (np : P.Nodup) (hx : x ≠ 0) :
    mass P (fun w => ((v w).ord x).toNat) ≤ sizeH d x := by
  apply Int.ofNat_le.mp
  unfold sizeH
  rw [mass_cast,mass_cast,←Int.zero_add (zsum (d.supp x) (fun a => (debt (v a) x:Int))),←d.principal _ hx,←zsum_add]
  apply Int.le_trans (b:=zsum P (fun w => (v w).ord x + (debt (v w) x:Int)))
  · apply zsum_mono
    intro w _
    simp only [debt,if_neg hx,pole]
    omega
  · apply zcompare np (d.nd x)
    · intro w _ hw
      simp [debt,hx,pole,d.off x hx w hw]
    · intro w _ _
      simp only [debt,if_neg hx,pole]
      omega

theorem local_sizeH (d : Divisors v) {z : F} (x y : F)
    (h : ∀ w, At (v w) z (-(debt (v w) x:Int) + -(debt (v w) y:Int))) :
    sizeH d z ≤ sizeH d x + sizeH d y := by
  apply Nat.le_trans _ (Nat.add_le_add (debt_le d (d.nd z) x) (debt_le d (d.nd z) y))
  rw [←mass_add]
  apply mass_mono
  intro w _
  apply debt_of_at
  exact (h w).lower (by omega)

theorem sizeH_sub (d : Divisors v) (x y : F) :
    sizeH d (x-y) ≤ sizeH d x + sizeH d y := by
  apply local_sizeH d
  intro w
  exact ((debt_at (v w) x).lower (by omega)).sub ((debt_at (v w) y).lower (by omega))

theorem sizeH_add (d : Divisors v) (x y : F) :
    sizeH d (x+y) ≤ sizeH d x + sizeH d y := by
  apply local_sizeH d
  intro w
  exact ((debt_at (v w) x).lower (by omega)).add ((debt_at (v w) y).lower (by omega))

theorem sizeH_mul (d : Divisors v) (x y : F) :
    sizeH d (x*y) ≤ sizeH d x + sizeH d y :=
  local_sizeH d _ _ fun w => (debt_at (v w) x).mul (debt_at (v w) y)

theorem sizeH_solve (d : Divisors v) (hy : y ≠ 0) (h : t*y=x) :
    sizeH d t ≤ sizeH d x + sizeH d y := by
  apply Nat.le_trans _ (Nat.add_le_add (debt_le d (d.nd t) x) (credit_le d (d.nd t) hy))
  rw [←mass_add]
  apply mass_mono
  intro w _
  by_cases ht : t=0
  · simp [debt,ht]
  have hx : x ≠ 0 := by grind
  have ho := (v w).prod _ _ ht hy
  rw [h] at ho
  simp only [debt,if_neg ht,if_neg hx,pole]
  omega

theorem sizeH_sum (d : Divisors v) (s : List ι) (f : ι → F) :
    sizeH d (fs s f) ≤ mass s (fun i => sizeH d (f i)) := by
  induction s with
  | nil => simp [fs]
  | cons i s ih =>
    rw [fs_cons,mass_cons]
    exact Nat.le_trans (sizeH_add d _ _) (Nat.add_le_add_left ih _)


/-- Rowwise application of a collection of linear forms.  No injectivity
of the map is assumed. -/
def projectRows {β : Type} (s : List ι) (π : β → ι → F) (X : ι → F) (j : β) :=
  fs s (fun i => π j i * X i)

variable {β : Type}

theorem projection_sub (s : List ι) (π : β → ι → F) (U W : ι → F) (j : β) :
    projectRows s π U j - projectRows s π W j =
      projectRows s π (fun i => U i - W i) j := by
  unfold projectRows
  rw [←fs_sub]
  exact fs_congr (fun i _ => by grind)

theorem projection_mono (s : List ι) (π : β → ι → F) (U W : ι → F) (u w : F)
    (h : ∀ i, u*U i=w*W i) (j : β) :
    u*projectRows s π U j = w*projectRows s π W j := by
  unfold projectRows
  rw [←fs_mul,←fs_mul]
  exact fs_congr (fun i _ => by have := h i; grind)

theorem projection_minor (s : List ι) (π : β → ι → F) (U W : ι → F) {a b : β}
    (h : wedge (projectRows s π U) (projectRows s π W) a b ≠ 0) :
    ∃ i j, wedge U W i j ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  have he : ∀ i j, U i * W j = W i * U j := by
    intro i j
    have hz : wedge U W i j = 0 :=
      Classical.byContradiction fun h' => hn ⟨i,j,h'⟩
    unfold wedge at hz
    grind
  apply h
  unfold wedge
  have hm : ∀ i, projectRows s π W b * U i = projectRows s π U b * W i := by
    intro i
    have ht := projection_mono s π W U (U i) (W i) (he i) b
    grind
  have hh := projection_mono s π U W _ _ hm a
  grind

theorem affine_intersection (d : Divisors v) (A B C D X : ι → F)
    (hA : ∀ i, sizeH d (A i) ≤ L) (hB : ∀ i, sizeH d (B i) ≤ L)
    (hC : ∀ i, sizeH d (C i) ≤ L) (hD : ∀ i, sizeH d (D i) ≤ L)
    (h₁ : ∃ r, ∀ i, X i = A i + r*(B i-A i))
    (h₂ : ∃ r, ∀ i, X i = C i + r*(D i-C i))
    (hn : ∃ i j, wedge (fun k => B k-A k) (fun k => D k-C k) i j ≠ 0) :
    ∀ i, sizeH d (X i) ≤ 19*L := by
  let U := fun i => B i-A i
  let W := fun i => D i-C i
  let Z := fun i => C i-A i
  have hu : ∀ i, sizeH d (U i) ≤ 2*L := by
    intro i
    exact Nat.le_trans (sizeH_sub d _ _) (by have := hB i; have := hA i; omega)
  have hw : ∀ i, sizeH d (W i) ≤ 2*L := by
    intro i
    exact Nat.le_trans (sizeH_sub d _ _) (by have := hD i; have := hC i; omega)
  have hz : ∀ i, sizeH d (Z i) ≤ 2*L := by
    intro i
    exact Nat.le_trans (sizeH_sub d _ _) (by have := hC i; have := hA i; omega)
  obtain ⟨p,q,hpq⟩ := hn
  have bound : ∀ Y : ι → F, (∀ i, sizeH d (Y i) ≤ 2*L) → sizeH d (wedge Y W p q) ≤ 8*L := by
    intro Y hy
    apply Nat.le_trans (sizeH_sub d _ _)
    apply Nat.le_trans (Nat.add_le_add (sizeH_mul d _ _) (sizeH_mul d _ _))
    have := hw p; have := hw q; have := hy p; have := hy q
    omega
  obtain ⟨t,ht⟩ := h₁
  obtain ⟨u,ht'⟩ := h₂
  have heq : ∀ i, Z i = t*U i - u*W i := by
    intro i
    unfold Z U W
    have h := ht i; have h' := ht' i
    grind
  have hc : t*wedge U W p q = wedge Z W p q := by
    unfold wedge
    rw [heq p,heq q]
    grind
  have hts : sizeH d t ≤ 16*L := by
    apply Nat.le_trans (sizeH_solve d hpq hc)
    have := bound Z hz; have := bound U hu
    change sizeH d (wedge Z W p q) + sizeH d (wedge U W p q) ≤ _
    omega
  intro i
  rw [ht i]
  apply Nat.le_trans (sizeH_add d _ _)
  apply Nat.le_trans (Nat.add_le_add_left (sizeH_mul d t (U i)) _)
  have := hA i; have := hu i
  omega

theorem affine_ratio_size (d : Divisors v) (A B C : ι → F) (r : F)
    (hA : ∀ i, sizeH d (A i) ≤ L) (hB : ∀ i, sizeH d (B i) ≤ L)
    (hC : ∀ i, sizeH d (C i) ≤ L)
    (hn : A ≠ B) (ha : ∀ i, C i=A i+r*(B i-A i)) : sizeH d r ≤ 4*L := by
  have hc : ∃ i, B i-A i ≠ 0 := by
    apply Classical.byContradiction
    intro h
    apply hn
    funext i
    have ht : B i-A i=0 := Classical.byContradiction fun hh => h ⟨i,hh⟩
    grind
  obtain ⟨i,hi⟩ := hc
  apply Nat.le_trans (sizeH_solve d hi (x:=C i-A i) (by rw [ha]; grind))
  apply Nat.le_trans (Nat.add_le_add (sizeH_sub d _ _) (sizeH_sub d _ _))
  have := hA i; have := hB i; have := hC i
  omega


/-- An omitted affine endpoint written first, with the other two kept
in their old order. The fourth (direction) vertex is not a scalar row. -/
def omitAt (e : Quad α) (x a b : α) :=
  (x=e.a ∧ a=e.b ∧ b=e.c) ∨ (x=e.b ∧ a=e.a ∧ b=e.c) ∨ (x=e.c ∧ a=e.a ∧ b=e.b)

variable {E : List (Quad α)} {S V : List α} {U : α → ι → F}
  {r : Quad α → F} {s : List ι} {π : β → ι → F} {D : α → β → F}
  {e : Quad α} {i a b : α}

/-- The full scalar evaluation rows and the given witness projection.
Only evidence from the original marks and labels occurs here. -/
structure FullAffine (V : List α) (E : List (Quad α)) (U : α → ι → F) (r : Quad α → F)
    (s : List ι) (π : β → ι → F) (D : α → β → F) : Prop where
  vertices : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V
  ratios : ∀ e ∈ E, r e ≠ 0 ∧ r e ≠ 1
  relation : ∀ e ∈ E, ∀ j, U e.c j=U e.a j+r e*(U e.b j-U e.a j)
  directions : ∀ e ∈ E, ∃ k : F, k ≠ 0 ∧ ∀ j,
    projectRows s π (U e.b) j - projectRows s π (U e.a) j = k*D e.d j
  nonzero : ∀ e ∈ E, ∃ j, D e.d j ≠ 0
  distinct : ∀ e ∈ E, ∀ f ∈ E, e.d ≠ f.d → ∃ p q, wedge (D e.d) (D f.d) p q ≠ 0

theorem FullAffine.omitted (w : FullAffine V E U r s π D)
    (he : e ∈ E) (ho : omitAt e i a b) :
    (∃ t, ∀ j, U i j = U a j + t*(U b j-U a j)) ∧
    (∃ k : F, k ≠ 0 ∧ ∀ j, projectRows s π (fun t => U b t-U a t) j = k * D e.d j) := by
  obtain ⟨hr,hr'⟩ := w.ratios _ he
  have hu := w.relation _ he
  obtain ⟨k,hk,hdir⟩ := w.directions _ he
  have hm : ∀ j, projectRows s π (fun t => U e.b t-U e.a t) j = k*D e.d j := by
    intro j
    rw [←projection_sub]
    exact hdir j
  have hs : ∀ (x y : α) (t : F), (∀ j, U x j-U y j=t*(U e.b j-U e.a j)) → t ≠ 0 →
      ∃ l : F, l ≠ 0 ∧ ∀ j, projectRows s π (fun z => U x z-U y z) j = l*D e.d j := by
    intro x y t ht hn
    refine ⟨t*k,by grind,?_⟩
    intro j
    have h := projection_mono s π (fun i => U x i-U y i) (fun i => U e.b i-U e.a i)
      1 t (fun l => by rw [ht]; grind) j
    rw [hm] at h
    grind
  rcases ho with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · refine ⟨⟨1/(1-r e),?_⟩,hs _ _ (r e-1) ?_ (by grind)⟩
    · intro j
      have ht : 1/(1-r e)*(1-r e)=1 := by grind
      rw [hu]
      grind
    · intro j
      rw [hu]; grind
  · refine ⟨⟨1/(r e),?_⟩,hs _ _ (r e) ?_ hr⟩
    · intro j
      have ht : 1/(r e)*r e=1 := by grind
      rw [hu]
      grind
    · intro j
      rw [hu]; grind
  · exact ⟨⟨r e,hu⟩,⟨k,hk,hm⟩⟩

def affineRestored (V S : List α) (E : List (Quad α)) :=
  ∀ i ∈ V, i ∉ S → ∃ e ∈ E, ∃ f ∈ E, e.d ≠ f.d ∧
    (∃ a ∈ S, ∃ b ∈ S, omitAt e i a b) ∧ (∃ c ∈ S, ∃ d ∈ S, omitAt f i c d)

/-- Two old, differently directed marks bound all omitted entries of the
same full scalar basis. The discarded row ratios need no height hypothesis. -/
theorem affine_reinsert (d : Divisors v) (w : FullAffine V E U r s π D)
    (restore : affineRestored V S E) (survive : ∀ i ∈ S, ∀ j, sizeH d (U i j) ≤ L) :
    (∀ i ∈ V, ∀ j, sizeH d (U i j) ≤ 19*L) ∧
      (∀ e ∈ E, scalarHeight d (r e) ≤ 76*L) := by
  have all : ∀ i ∈ V, ∀ j, sizeH d (U i j) ≤ 19*L := by
    intro i hi
    by_cases hm : i ∈ S
    · intro j
      have := survive i hm j
      omega
    obtain ⟨e,he,f,hf,hne,⟨a,ha,b,hb,h₁⟩,c,hc,z,hz,h₂⟩ := restore i hi hm
    obtain ⟨hr,⟨k,hk,hk'⟩⟩ := w.omitted he h₁
    obtain ⟨hr',⟨l,hl,hl'⟩⟩ := w.omitted hf h₂
    obtain ⟨p,q,hpq⟩ := w.distinct e he f hf hne
    apply affine_intersection d _ _ _ _ _ (survive a ha) (survive b hb)
      (survive c hc) (survive z hz) hr hr'
    apply projection_minor s π _ _ (a:=p) (b:=q)
    unfold wedge
    rw [hk',hk',hl',hl']
    unfold wedge at hpq
    have hmul : k*l*(D e.d p * D f.d q - D e.d q * D f.d p) ≠ 0 := by grind
    grind
  refine ⟨all,?_⟩
  intro e he
  obtain ⟨ha,hb,hc⟩ := w.vertices e he
  have hne : U e.a ≠ U e.b := by
    intro ht
    obtain ⟨k,hk,hk'⟩ := w.directions e he
    obtain ⟨j,hj⟩ := w.nonzero e he
    have h := hk' j
    rw [ht] at h
    grind
  rw [←sizeH_nz d (w.ratios e he).1]
  have h := affine_ratio_size d _ _ _ _ (all e.a ha) (all e.b hb) (all e.c hc)
    hne (w.relation e he)
  omega


end
end CapVal101
#print axioms CapVal101.affine_reinsert
#print axioms CapVal101.affine_intersection
#print axioms CapVal101.sizeH_solve
