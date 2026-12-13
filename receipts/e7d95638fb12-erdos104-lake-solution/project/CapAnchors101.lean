import CapWide101

/-!
# Selecting a common affine scale without order-statistic bins

All vertex/edge counts refer to the original lists. A sparsity loss is
charged at a fixed first endpoint to a farthest bad endpoint. Two
independent vertex anchors give a single common chart on many records.
-/

namespace CapAnchors101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101

variable {R V I : Type} [Field R]

noncomputable def tally (R : Type) [Field R] (l : List I) (P : I → Prop) : R :=
  mass l (fun e => mask (P e) 1)

theorem tally_cnt (l : List I) (P : I → Prop) :
    tally R l P=cnt R (choose l P).length := by
  have h := mass_choose l P (fun _ => (1:R))
  rw [mass_const] at h
  unfold tally
  grind

theorem tally_all (l : List I) : tally R l (fun _ => True)=cnt R l.length := by
  unfold tally
  simp only [mask_true True.intro,mass_const]
  grind

theorem tally_parts (l : List I) (P : I → Prop) :
    tally R l P+tally R l (fun e => ¬P e)=cnt R l.length := by
  have h := mass_partition l P (fun _ => (1:R))
  rw [mass_choose,mass_choose,mass_const] at h
  unfold tally
  grind

theorem swap_mass (s : List V) (l : List I) (f : V → I → R) :
    mass s (fun v => mass l (f v)) = mass l (fun e => mass s (fun v => f v e)) := by
  induction s with
  | nil => simp only [mass_nil,mass_zero]
  | cons v s ih =>
    rw [mass_cons,ih]
    simp only [mass_cons,mass_add]

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
  {s : List V} {l : List I} {P Q : I → Prop} {k : R}

theorem tally_le (l : List I) (h : ∀ e ∈ l, P e → Q e) : tally R l P ≤ tally R l Q := by
  apply mass_le
  intro e he
  have := h e he
  unfold mask
  split <;> split <;> grind

theorem tally_pos (l : List I) (P : I → Prop) : 0 ≤ tally R l P :=
  mass_nonneg _ (fun _ _ => mask_nonneg _ (by grind))

theorem tally_union (l : List I) {A B D : I → Prop}
    (h : ∀ e ∈ l, D e → A e ∨ B e) :
    tally R l D ≤ tally R l A+tally R l B := by
  unfold tally
  rw [← mass_add]
  apply mass_le
  intro e he
  have := h e he
  unfold mask
  split <;> split <;> split <;> grind

theorem last_of_list (s : List V) (f : V → R) (P : V → Prop)
    (h : ∃ x ∈ s, P x) :
    ∃ x ∈ s, P x ∧ ∀ u ∈ s, P u → f u ≤ f x := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    by_cases hs : ∃ x ∈ s, P x
    · obtain ⟨x,hx,hp,hm⟩ := ih hs
      by_cases ha : P a ∧ f x < f a
      · refine ⟨a,List.mem_cons_self,ha.1,?_⟩
        intro u hu hpu
        rcases List.mem_cons.mp hu with rfl | hu
        · grind
        · have := hm u hu hpu
          grind
      · refine ⟨x,List.mem_cons_of_mem a hx,hp,?_⟩
        intro u hu hpu
        rcases List.mem_cons.mp hu with rfl | hu
        · grind
        · exact hm u hu hpu
    · have hpa : P a := by
        obtain ⟨x,hx,hp⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hp
        · exact False.elim (hs ⟨x,hx,hp⟩)
      refine ⟨a,List.mem_cons_self,hpa,?_⟩
      intro u hu hpu
      rcases List.mem_cons.mp hu with rfl | hu
      · grind
      · exact False.elim (hs ⟨u,hu,hpu⟩)

theorem average (s : List V) (f : V → R) (hp : 0 < s.length)
    (h : k*cnt R s.length ≤ mass s f) : ∃ v ∈ s, k ≤ f v := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos hp
  obtain ⟨v,hv,_,hmax⟩ := last_of_list s f (fun _ => True) ⟨a,ha,True.intro⟩
  have hh := mass_le s (f := f) (g := fun _ => f v) (fun w hw => hmax w hw True.intro)
  rw [mass_const] at hh
  exact ⟨v,hv,le_mul_cancel (cnt_pos hp) (by grind)⟩

theorem popular (s : List V) (l : List I) (P : V → I → Prop)
    (hp : 0 < s.length) (h : k*cnt R s.length ≤ mass l (fun e => tally R s (fun v => P v e))) :
    ∃ v ∈ s, k ≤ tally R l (P v) := by
  apply average s (fun v => tally R l (P v)) hp
  unfold tally
  rw [swap_mass]
  exact h

structure Simple (s : List V) (l : List I) (A B : I → V) : Prop where
  nodup : l.Nodup
  mem : ∀ e ∈ l, A e ∈ s ∧ B e ∈ s
  inj : ∀ e ∈ l, ∀ f ∈ l, A e=A f → B e=B f → e=f

variable {A B : I → V}

theorem Simple.charge (h : Simple s l A B)
    (hf : ∀ a ∈ s, ∃ Q : V → Prop, tally R s Q ≤ k ∧
      ∀ e ∈ l, P e → A e=a → Q (B e)) :
    tally R l P ≤ cnt R s.length*k := by
  let D := fun z : V×V => ∃ e ∈ l, P e ∧ A e=z.2 ∧ B e=z.1
  let f := fun z => mask (D z) (1:R)
  have hi := mass_inj l (cart s s) (fun e => (B e,A e)) f
    (fun _ => mask_nonneg _ (by grind)) h.nodup
    (fun e he => cart_mem (h.mem e he).2 (h.mem e he).1)
    (fun e he e' he' h' => h.inj e he e' he' (Prod.mk.inj h').2 (Prod.mk.inj h').1)
  have h₁ : tally R l P ≤ mass l (fun e => f (B e,A e)) :=
    tally_le l (Q := fun e => D (B e,A e)) (fun e he hp => ⟨e,he,hp,rfl,rfl⟩)
  have h₂ : mass (cart s s) f ≤ cnt R s.length*k := by
    rw [mass_cart,← mass_const]
    apply mass_le
    intro a ha
    obtain ⟨Q,hQ,hQ'⟩ := hf a ha
    refine Std.IsPreorder.le_trans _ _ _ ?_ hQ
    apply tally_le s (P := fun b => D (b,a))
    rintro b _ ⟨e,he,hp,h₃,h₄⟩
    change B e=b at h₄
    rw [← h₄]
    exact hQ' e he hp h₃
  exact Std.IsPreorder.le_trans _ _ _ h₁ (Std.IsPreorder.le_trans _ _ _ hi h₂)

theorem Simple.farthest (h : Simple s l A B) (hk : 0 ≤ k) (f : I → R)
    (hf : ∀ e ∈ l, P e → ∃ Q : V → Prop, tally R s Q ≤ k ∧
      ∀ e' ∈ l, P e' → A e'=A e → f e' ≤ f e → Q (B e')) :
    tally R l P ≤ cnt R s.length*k := by
  apply h.charge
  intro a _
  by_cases hn : ∃ e ∈ l, P e ∧ A e=a
  · obtain ⟨e,he,⟨hp,ha⟩,hmax⟩ := last_of_list l f _ hn
    obtain ⟨Q,hQ,h₁⟩ := hf e he hp
    exact ⟨Q,hQ,fun e' he' hp' ha' => h₁ e' he' hp' (by grind) (hmax e' he' ⟨hp',ha'⟩)⟩
  · refine ⟨fun _ => False,?_,fun e he hp ha => hn ⟨e,he,hp,ha⟩⟩
    unfold tally
    simp only [mask_false (show ¬False from id),mass_zero]
    exact hk

def Between (x : V → R) (a b v : V) := x a ≤ x v ∧ x v ≤ x b

theorem sparse_intervals (h : Simple s l A B) (hk : 0 ≤ k) (x : V → R)
    (hab : ∀ e ∈ l, x (A e) ≤ x (B e)) :
    tally R l (fun e => tally R s (Between x (A e) (B e)) < k) ≤ cnt R s.length*k := by
  apply h.farthest hk (fun e => x (B e))
  intro e _ he
  refine ⟨Between x (A e) (B e),by grind,?_⟩
  intro e' he' _ ha hb
  have := hab e' he'
  unfold Between
  grind

def NearA (x : V → R) (a b v : V) :=
  x a ≤ x v ∧ 4*(x b-x v) ≥ x b-x a

def FarB (x : V → R) (a b c v : V) :=
  4*(x v-x b) ≥ x b-x a ∧ x v ≤ x c

def Bad (s : List V) (k : R) (x : V → R) (a b c : V) :=
  k ≤ tally R s (Between x a b) ∧ tally R s (NearA x a b) < k ∧
    tally R s (FarB x a b c) < k

variable {C D : I → V} {x : V → R}

theorem bad_outer (h : Simple s l A C) (hk : 0 ≤ k)
    (hab : ∀ e ∈ l, x (A e) < x (B e) ∧ x (B e)-x (A e) ≤ x (C e)-x (B e)) :
    tally R l (fun e => Bad s k x (A e) (B e) (C e)) ≤ cnt R s.length*k := by
  apply h.farthest hk (fun e => x (C e))
  intro e he hbad
  have h₁ := hab e he
  refine ⟨FarB x (A e) (B e) (C e),by have := hbad.2.2; grind,?_⟩
  intro e' he' hbad' ha hc
  have h₂ := hab e' he'
  have h₃ : 3*(x (B e)-x (A e)) < 4*(x (B e')-x (A e')) := by
    apply Classical.byContradiction
    intro hn
    have hh : tally R s (Between x (A e') (B e')) ≤ tally R s (NearA x (A e) (B e)) := by
      apply tally_le
      intro v _ hv
      unfold Between at hv
      unfold NearA
      grind
    have hl := hbad'.1
    have hu := hbad.2.1
    grind
  unfold FarB
  grind

def Oriented (x : V → R) (a b c d : V) : Prop :=
  x a < x b ∧ x b-x a ≤ x c-x b ∧ (x c-x a ≤ x d-x b ∨ x c-x a ≤ x b-x d)

def Good (s : List V) (k : R) (x : V → R) (a b c : V) : Prop :=
  k ≤ tally R s (Between x a b) ∧ k ≤ tally R s (Between x b c) ∧
  (k ≤ tally R s (NearA x a b) ∨ k ≤ tally R s (FarB x a b c))

theorem good_many (h₁ : Simple s l A B) (h₂ : Simple s l B C)
    (h₃ : Simple s l A C) (hk : 0 ≤ k)
    (hab : ∀ e ∈ l, Oriented x (A e) (B e) (C e) (D e)) :
    cnt R l.length ≤ tally R l (fun e => Good s k x (A e) (B e) (C e)) +
      3*cnt R s.length*k := by
  let BA := fun e => tally R s (Between x (A e) (B e)) < k
  let BC := fun e => tally R s (Between x (B e) (C e)) < k
  let H := fun e => Bad s k x (A e) (B e) (C e)
  let G := fun e => Good s k x (A e) (B e) (C e)
  have hA : tally R l BA ≤ cnt R s.length*k :=
    sparse_intervals h₁ hk x (fun e he => by have := (hab e he).1; grind)
  have hB : tally R l BC ≤ cnt R s.length*k :=
    sparse_intervals h₂ hk x (fun e he => by have := hab e he; unfold Oriented at *; grind)
  have hC : tally R l H ≤ cnt R s.length*k :=
    bad_outer h₃ hk (B := B) (fun e he => ⟨(hab e he).1,(hab e he).2.1⟩)
  have h₄ := tally_union (R := R) l (A := BA) (B := BC) (D := fun e => BA e ∨ BC e)
    (fun _ _ h => h)
  have h₅ := tally_union (R := R) l (A := fun e => BA e ∨ BC e) (B := H)
    (D := fun e => ¬G e) (by
      intro e _ hn
      unfold G Good at hn
      unfold BA BC H Bad
      grind)
  have h₆ := tally_parts (R := R) l G
  change cnt R l.length ≤ tally R l G+_
  grind

def Anchored (x : V → R) (a b c z w : V) : Prop :=
  x a ≤ x z ∧ x z ≤ x b ∧ x b ≤ x w ∧ x w ≤ x c ∧
  x b-x a ≤ 4*(x w-x z) ∧ x z < x w

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem product_tally (s : List V) (P Q : V → Prop) :
    tally R (cart s s) (fun z => P z.1 ∧ Q z.2) = tally R s P*tally R s Q := by
  unfold tally
  rw [mass_cart,← mass_mul]
  apply mass_congr
  intro y _
  simp only
  by_cases h : Q y
  · simp only [h,and_true,mask_true True.intro]; grind
  · simp only [h,and_false,mask_false (show ¬False from id),mass_zero]; grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem cart_cnt (s : List V) : cnt R (cart s s).length=cnt R s.length*cnt R s.length := by
  have h := product_tally (R := R) s (fun _ => True) (fun _ => True)
  simp only [and_self,tally_all] at h
  exact h

theorem anchor_tally {a b c d : V} (ho : Oriented x a b c d) (hg : Good s k x a b c)
    (hk : 0 ≤ k) :
    k*k ≤ tally R (cart s s) (fun z => Anchored x a b c z.1 z.2) := by
  have ha := ho.1
  rcases hg with ⟨h₁,h₂,h₃|h₃⟩
  · have h := mul_le hk hk h₃ h₂
    rw [← product_tally] at h
    refine Std.IsPreorder.le_trans _ _ _ h ?_
    apply tally_le
    intro z _ hz
    unfold NearA Between at hz
    unfold Anchored
    grind
  · have h := mul_le hk hk h₁ h₃
    rw [← product_tally] at h
    refine Std.IsPreorder.le_trans _ _ _ h ?_
    apply tally_le
    intro z _ hz
    unfold FarB Between at hz
    unfold Anchored
    grind

theorem anchor_sum (h₁ : Simple s l A B) (h₂ : Simple s l B C)
    (h₃ : Simple s l A C) (hk : 0 ≤ k)
    (ha : ∀ e ∈ l, Oriented x (A e) (B e) (C e) (D e)) :
    (cnt R l.length-3*cnt R s.length*k)*(k*k) ≤
      mass l (fun e => tally R (cart s s) (fun z => Anchored x (A e) (B e) (C e) z.1 z.2)) := by
  let G := fun e => Good s k x (A e) (B e) (C e)
  have hn := good_many h₁ h₂ h₃ hk ha
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right
    (by unfold G; grind : cnt R l.length-3*cnt R s.length*k ≤ tally R l G) (sq_nonneg k)
  refine Std.IsPreorder.le_trans _ _ _ h₄ ?_
  unfold tally
  rw [← mass_mul_right]
  apply mass_le
  intro e he
  by_cases hg : G e
  · rw [mask_true hg]
    have h := anchor_tally (ha e he) hg hk
    unfold tally at h
    grind
  · rw [mask_false hg]
    have hh := tally_pos (R := R) (cart s s)
      (fun z => Anchored x (A e) (B e) (C e) z.1 z.2)
    unfold tally at hh
    grind

theorem anchors (h₁ : Simple s l A B) (h₂ : Simple s l B C)
    (h₃ : Simple s l A C) (hk : 0 < k) (hs : 0 < s.length)
    (hd : 4*k*(cnt R s.length*cnt R s.length) ≤ cnt R l.length)
    (ha : ∀ e ∈ l, Oriented x (A e) (B e) (C e) (D e)) :
    ∃ z w : V, x z < x w ∧ ∃ l' : List I, l'.Sublist l ∧
      k*k*k*(cnt R s.length*cnt R s.length) ≤ cnt R l'.length ∧
      ∀ e ∈ l', Anchored x (A e) (B e) (C e) z w := by
  let N := cnt R s.length
  have hN : 0 < N := cnt_pos hs
  have h₄ := anchor_sum h₁ h₂ h₃ (OrderedRing.mul_pos hk hN |> fun h => by
    grind : 0 ≤ k*N) ha
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_right (by unfold N; grind :
    k*(N*N) ≤ cnt R l.length-3*cnt R s.length*(k*N)) (sq_nonneg (k*N))
  have h₆ : 0 < (cart s s).length := by
    have hh : 0 < cnt R (cart s s).length := by rw [cart_cnt]; exact OrderedRing.mul_pos hN hN
    by_cases he : (cart s s).length=0
    · rw [he,cnt_zero] at hh; grind
    · omega
  let T := k*k*k*(N*N)
  have h₇ : T*cnt R (cart s s).length ≤ (cnt R l.length-3*cnt R s.length*(k*N))*(k*N*(k*N)) := by
    rw [cart_cnt]
    unfold T N at *
    grind
  let P := fun (z : V×V) e => Anchored x (A e) (B e) (C e) z.1 z.2
  obtain ⟨z,_,hz⟩ := popular (cart s s) l P h₆ (Std.IsPreorder.le_trans _ _ _ h₇ h₄)
  rw [tally_cnt] at hz
  have hp : 0 < T :=
    OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hk hk) hk) (OrderedRing.mul_pos hN hN)
  have hn : choose l (P z) ≠ [] := by
    intro he
    rw [he,List.length_nil,cnt_zero] at hz
    grind
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ hn
  have he' := ((mem_choose l (P z)).mp he).2
  exact ⟨z.1,z.2,he'.2.2.2.2.2,choose l (P z),sub_choose _ _,hz,
    fun _ hm => ((mem_choose l (P z)).mp hm).2⟩

def affine (x : V → R) (z w : V) (v : V) : R := (x v-x z)/(x w-x z)

def Opposites (x : V → R) (a b c d : V) : Prop :=
  Box 4 (x a) ∧ Box 4 (x b) ∧ 1 ≤ x c-x a ∧ (1 ≤ x d-x b ∨ 1 ≤ x b-x d)

theorem affine_opposites {a b c d z w : V} (ho : Oriented x a b c d)
    (h : Anchored x a b c z w) :
    Opposites (affine x z w) a b c d := by
  let U := affine x z w
  unfold Anchored at h
  unfold Oriented at ho
  have hp : 0 < x w-x z := by grind
  have he (v : V) : U v*(x w-x z)=x v-x z := Field.div_mul_cancel (by grind)
  have hr {u v : R} (h : u*(x w-x z) ≤ v*(x w-x z)) : u ≤ v :=
    le_mul_cancel hp (by grind)
  have ha := he a
  have hb := he b
  have hc := he c
  have hd := he d
  change Box 4 (U a) ∧ Box 4 (U b) ∧ 1 ≤ U c-U a ∧ (1 ≤ U d-U b ∨ 1 ≤ U b-U d)
  refine ⟨⟨hr (by grind),hr (by grind)⟩,⟨hr (by grind),hr (by grind)⟩,hr (by grind),?_⟩
  rcases ho.2.2 with h₁|h₁
  · exact .inl (hr (by grind))
  · exact .inr (hr (by grind))

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem affine_graph (x y : V → R) (z w : V) (h : x w-x z ≠ 0) (m b : R) :
    ∃ M B : R, ∀ v, y v=m*x v+b → y v=M*affine x z w v+B := by
  refine ⟨m*(x w-x z),m*x z+b,?_⟩
  intro v hv
  have he : affine x z w v*(x w-x z)=x v-x z := Field.div_mul_cancel h
  rw [hv]
  have hh := congrArg (fun a => m*a) he
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem affine_cap {y : V → R} (h : Cap s x y) {z w : V} (hp : x w-x z ≠ 0) :
    Cap s (affine x z w) y := by
  intro m b
  let M := m/(x w-x z)
  have hM : M*(x w-x z)=m := Field.div_mul_cancel hp
  obtain ⟨l,hl,he⟩ := h M (b-M*x z)
  refine ⟨l,hl,?_⟩
  intro v hv hh
  have he' : affine x z w v*(x w-x z)=x v-x z := Field.div_mul_cancel hp
  apply he v hv
  rw [hh,← hM]
  have := congrArg (fun a => M*a) he'
  grind

/-- One-pivot form, also useful for a close pair after the pole change.
No bound on coordinate multiplicity across distinct records is used. -/
theorem pivot (h : Simple s l A B) (hk : 0 < k) (hs : 0 < s.length)
    (hd : 2*k*(cnt R s.length*cnt R s.length) ≤ cnt R l.length)
    (ha : ∀ e ∈ l, x (A e) ≤ x (B e)) :
    ∃ z ∈ s, ∃ l' : List I, l'.Sublist l ∧
      k*k*(cnt R s.length*cnt R s.length) ≤ cnt R l'.length ∧
      ∀ e ∈ l', Between x (A e) (B e) z := by
  let N := cnt R s.length
  have hN : 0 < N := cnt_pos hs
  have hp : 0 < k*N := OrderedRing.mul_pos hk hN
  let f := fun e => tally R s (Between x (A e) (B e))
  let D := fun e => f e < k*N
  have h₁ : tally R l D ≤ N*(k*N) := sparse_intervals h (by grind) x ha
  have h₂ := tally_parts (R := R) l D
  have h₃ : k*(N*N) ≤ tally R l (fun e => ¬D e) := by
    change 2*k*(N*N) ≤ _ at hd
    grind
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right h₃ (by grind : 0 ≤ k*N)
  have h₅ : tally R l (fun e => ¬D e) * (k*N) ≤ mass l f := by
    unfold tally
    rw [← mass_mul_right]
    apply mass_le
    intro e _
    have hf : 0 ≤ f e := tally_pos _ _
    unfold D mask
    split <;> grind
  have h₆ : k*k*(N*N)*cnt R s.length ≤ mass l f := by
    change k*k*(N*N)*N ≤ _
    grind
  let P := fun z e => Between x (A e) (B e) z
  obtain ⟨z,hz,hh⟩ := popular s l P hs h₆
  rw [tally_cnt] at hh
  exact ⟨z,hz,choose l (P z),sub_choose _ _,hh,fun _ he => ((mem_choose _ _).mp he).2⟩

end CapAnchors101

#print axioms CapAnchors101.Simple.charge
#print axioms CapAnchors101.Simple.farthest
#print axioms CapAnchors101.sparse_intervals
#print axioms CapAnchors101.bad_outer
#print axioms CapAnchors101.good_many
#print axioms CapAnchors101.anchor_tally
#print axioms CapAnchors101.anchors
#print axioms CapAnchors101.affine_opposites
#print axioms CapAnchors101.affine_graph
#print axioms CapAnchors101.affine_cap
#print axioms CapAnchors101.pivot
