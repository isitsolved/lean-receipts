import CapAD101
namespace CapAD101
open Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {α β ω : Type} {V S : List α} {k D H U B : Nat}
  {E : List (Quad α)} {J : List β} {Z : β → α → Prop}
  {places : List ω} {G : ω → α → α → Nat} {A : β → ω → α → Nat}
  {mode : Mode}

/-! The original powers of T are inessential.  Here D itself is the large
parameter; q=⌊n/D³⌋ and L=⌊n/D¹⁰⌋.  This gives an exact finite ε-statement. -/

theorem scale_m (hD : 2 ≤ D) (hm : 2*(k+2) = (D+1)*(D+2)) :
    k+3 ≤ 2*D^2 ∧ D*D ≤ 2*(k+1) := by
  have h := Nat.mul_le_mul_left D hD
  rw [Nat.pow_two]
  rw [Nat.add_mul,Nat.mul_add D D 2, Nat.one_mul] at hm
  omega

theorem scale_heavy {n L B : Nat} (hD : 0 < D) (hl : 0 < L) (hn : n ≤ D^10*(L+1))
    (hb : D^21*B ≤ n^2) : D*B ≤ 2*(L*(L+1)) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=20) hD)
  have hsmall : (L+1)^2 ≤ 2*(L*(L+1)) := by
    rw [Nat.pow_two, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  calc
    _ = D^21*B := by rw [Nat.pow_succ D 20,Nat.mul_assoc]
    _ ≤ n^2 := hb
    _ ≤ (D^10*(L+1))^2 := Nat.pow_le_pow_left hn _
    _ = D^20*(L+1)^2 := by rw [Nat.mul_pow, Nat.pow_two (D^10), ← Nat.pow_add]
    _ ≤ _ := Nat.mul_le_mul_left _ hsmall

theorem scale_mixed {n L j : Nat} (hD : 0 < D) (hk : k+3 ≤ 2*D^2)
    (hl : D^10*L ≤ n) (hj : j ≤ D^4) :
    D*(L*n*j*(k+3)*D) ≤ 2*n^2 := by
  have h₈ := Nat.le_trans (Nat.mul_le_mul_right L
    (Nat.pow_le_pow_right hD (show 8 ≤ 10 by decide))) hl
  calc
    _ ≤ D*(L*n*D^4*(2*D^2)*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hj) hk))
    _ = 2*((D^8*L)*n) := by
      rw [show D^8 = D^4*D^2*(D*D) by
        rw [← Nat.pow_add, ← Nat.pow_two D, ← Nat.pow_add]]
      ac_rfl
    _ ≤ 2*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₈)
    _ = _ := by rw [Nat.pow_two]

theorem scale_small {n L q : Nat} (hD : 0 < D) (hk : k+3 ≤ 2*D^2)
    (hl : D^10*L ≤ n) (hq : D^3*q ≤ n) :
    D*(2*k*(q+2*L))^2 ≤ 144*n^2 := by
  have h₃ := Nat.le_trans (Nat.mul_le_mul_right L
    (Nat.pow_le_pow_right hD (show 3 ≤ 10 by decide))) hl
  have hu : D*(2*k*(q+2*L)) ≤ 12*n := by
    calc
      _ ≤ D*(2*(2*D^2)*(q+2*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (by omega)))
      _ = 4*(D^3*q+2*(D^3*L)) := by grind
      _ ≤ 12*n := by omega
  calc
    _ ≤ D^2*(2*k*(q+2*L))^2 := Nat.mul_le_mul_right _ (by
      rw [Nat.pow_two]
      exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one D).symm) (Nat.mul_le_mul_left _ hD))
    _ = (D*(2*k*(q+2*L)))^2 := (Nat.mul_pow _ _ _).symm
    _ ≤ (12*n)^2 := Nat.pow_le_pow_left hu _
    _ = _ := by rw [Nat.mul_pow]

theorem scale_budget {n K L j U B q : Nat} (hD : 0 < D)
    (hm : k+3 ≤ 2*D^2 ∧ D*D ≤ 2*(k+1))
    (hl : D^10*L ≤ n) (hq : D^3*q ≤ n) (hj : j ≤ D^4)
    (hu : D^5*U ≤ n^2) (hb : D*B ≤ 2*K) :
    D * ((k+1)*(12*K*j*U + 12*B*n^2 + 2*K*L*n*j*(k+2+1)*D) +
      K * (4*n^2*D + 2*(k+1)*(2*k*(q+2*L))^2)) ≤
      ((k+1)*K)*(336*n^2) := by
  have h₁ : D*(j*U) ≤ n^2 := by
    apply Nat.le_trans _ hu
    rw [Nat.pow_succ D 4,Nat.mul_comm (D^4),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hj)
  have h₂ := scale_mixed hD hm.1 hl hj
  have h₃ := scale_small hD hm.1 hl hq
  have h₄ := hm.2
  have hA := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (12*K) h₁)
    (Nat.mul_le_mul_left (12*n^2) hb)) (Nat.mul_le_mul_left (2*K) h₂)
  have hB := Nat.add_le_add (Nat.mul_le_mul_left (4*n^2) h₄)
    (Nat.mul_le_mul_left (2*(k+1)) h₃)
  have hz := Nat.add_le_add (Nat.mul_le_mul_left (k+1) hA) (Nat.mul_le_mul_left K hB)
  apply Nat.le_trans (Nat.le_of_eq _) (Nat.le_trans hz (Nat.le_of_eq _))
  · clear hA hB hz; grind
  · clear hA hB hz; grind


/-- Degree-only normalization. A single irreducible curve may contain many
vertices, but at most U marks with two of its vertices. -/
theorem degree_gain (d : ADData V S E places G J Z A mode k D H U B)
    (r : RowData S places G k (V.length / D^3) D H)
    (hD : 2 ≤ D) (hm : 2*(k+2) = (D+1)*(D+2)) (hn : D^10 ≤ V.length)
    (hj : J.length ≤ D^4) (hu : D^5*U ≤ V.length^2) (hb : D^21*B ≤ V.length^2) :
    D * totalCost mode places G E ≤ 336*V.length^2*H := by
  let L := V.length / D^10
  have hd : 0 < D := by omega
  have hL : 0 < L := Nat.div_pos hn (Nat.pow_pos hd)
  have hb' := scale_heavy hd hL (Nat.le_of_lt (Nat.lt_mul_div_succ V.length (Nat.pow_pos hd))) hb
  have hbud := scale_budget hd (scale_m hD hm) (Nat.mul_div_le V.length (D^10))
      (Nat.mul_div_le V.length (D^3)) hj hu hb'
  have h := Nat.mul_le_mul_left D (finite_AD d r L)
  apply Nat.le_of_mul_le_mul_left _
    (Nat.mul_pos (show 0 < k+1 by omega) (Nat.mul_pos hL (show 0 < L+1 by omega)))
  rw [Nat.mul_left_comm _ D, ← Nat.mul_assoc _ (336*V.length^2)]
  apply Nat.le_trans h
  rw [← Nat.mul_assoc D]
  exact Nat.mul_le_mul_right _ hbud

/-- An integer form of ε-AD. For density ≥1/M and target ε=1/N,
fix D ≥ max(2,336MN), then take n sufficiently large to ensure the
indicated curve and single-place bounds; the order matters. -/
theorem epsilon_AD (d : ADData V S E places G J Z A mode k D H U B)
    (r : RowData S places G k (V.length / D^3) D H)
    (M N : Nat) (hD : 2 ≤ D) (ht : 336*M*N ≤ D)
    (hm : 2*(k+2) = (D+1)*(D+2)) (hn : D^10 ≤ V.length)
    (hj : J.length ≤ D^4) (hu : D^5*U ≤ V.length^2) (hb : D^21*B ≤ V.length^2)
    (dense : V.length^2 ≤ M * E.length) :
    N * totalCost mode places G E ≤ E.length * H := by
  have h := degree_gain d r hD hm hn hj hu hb
  have hn' : 0 < V.length^2 := Nat.pow_pos (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hn)
  have hm' : 0 < M := Nat.pos_of_ne_zero fun hz => by rw [hz,Nat.zero_mul] at dense; omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < 336 by decide) hm')
  calc
    _ = 336*M*N*totalCost mode places G E := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ ht
    _ ≤ _ := h
    _ ≤ 336*(M*E.length)*H := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dense)
    _ = _ := by ac_rfl


def pop (V : List α) (P : α → Prop) := mass V (fun x => tick (P x))

theorem pop_complement (V : List α) (P : α → Prop) :
    pop V P + (V.filter (fun x => decide (¬P x))).length = V.length := by
  induction V with
  | nil => simp [pop]
  | cons a V ih =>
    unfold pop at *
    by_cases h : P a <;> simp [h] at ih ⊢ <;> omega

/-- Repeatedly remove a large irreducible zero set.  Labels need not form
a finite set.  A selected curve has enough points in the *original* V to
fix its equation by minors. -/
theorem peel (V : List α) (nd : V.Nodup) (Z : β → α → Prop) (n T : Nat) :
    ∃ (S : List α) (J : List β), S.Nodup ∧ (∀ x ∈ S, x ∈ V) ∧
      (∀ x ∈ V, x ∈ S ∨ ∃ j ∈ J, Z j x) ∧
      J.length*n + T*S.length ≤ T*V.length ∧
      (∀ j ∈ J, n < T*pop V (Z j)) ∧ (∀ j, T*pop S (Z j) ≤ n) := by
  by_cases h : ∀ j, T*pop V (Z j) ≤ n
  · exact ⟨V,[],nd,fun _ hx => hx,fun _ hx => Or.inl hx,by simp,by simp,h⟩
  obtain ⟨j,hj⟩ := Classical.not_forall.mp h
  let V' := V.filter (fun x => decide (¬Z j x))
  have hsub : ∀ x ∈ V', x ∈ V := fun _ hx => (List.mem_filter.mp hx).1
  have nd' : V'.Nodup := nd.sublist List.filter_sublist
  have hc : pop V (Z j) + V'.length = V.length := pop_complement _ _
  have hpos : pop V (Z j) ≠ 0 := by intro hz; rw [hz,Nat.mul_zero] at hj; omega
  have hlt : V'.length < V.length := by omega
  obtain ⟨S,J,ns,sub,cover,size,big,small⟩ := peel V' nd' Z n T
  refine ⟨S,j::J,ns,fun x hx => hsub x (sub _ hx),?_,?_,?_,small⟩
  · intro x hx
    by_cases hz : Z j x
    · exact Or.inr ⟨j,by simp,hz⟩
    · have hm : x ∈ V' := List.mem_filter.mpr ⟨hx,decide_eq_true hz⟩
      rcases cover x hm with hs | ⟨i,hi,hz'⟩
      · exact Or.inl hs
      · exact Or.inr ⟨i,by simp [hi],hz'⟩
  · rw [List.length_cons,Nat.succ_mul,←hc,Nat.mul_add]
    omega
  · intro i hi
    rcases List.mem_cons.mp hi with he | hi
    · subst i; omega
    · apply Nat.lt_of_lt_of_le (big i hi)
      exact Nat.mul_le_mul_left _ (mass_subset nd' hsub _)
termination_by V.length
decreasing_by exact hlt

theorem union_charge {P : α → Prop} (hcov : ∀ x ∈ S, P x → ∃ j ∈ J, Z j x) :
    pop S P ≤ mass J (fun j => pop S (Z j)) := by
  unfold pop
  rw [mass_comm]
  apply mass_mono
  intro x hx
  by_cases h : P x
  · obtain ⟨j,hj,hz⟩ := hcov x hx h
    simpa [h,hz] using mass_elem hj (fun i => tick (Z i x))
  · simp [h]

theorem union_small {P : α → Prop} {n : Nat} (hD : 0 < D)
    (hsmall : ∀ j, D^4 * pop S (Z j) ≤ n)
    (hl : J.length ≤ D) (hcov : ∀ x ∈ S, P x → ∃ j ∈ J, Z j x) :
    pop S P ≤ n / D^3 := by
  have h := Nat.mul_le_mul_left (D^4) (union_charge hcov)
  rw [← mass_mul] at h
  have h' := Nat.le_trans h (mass_mono (fun j _ => hsmall j))
  rw [mass_const] at h'
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos hD)).mpr
  apply Nat.le_of_mul_le_mul_left _ hD
  rw [Nat.mul_comm (pop S P),←Nat.mul_assoc,Nat.mul_comm D (D^3),← Nat.pow_succ]
  exact Nat.le_trans h' (Nat.mul_le_mul_right _ hl)


def proper (e : Quad α) := [e.a,e.b,e.c,e.d].Nodup

theorem own_pairs {e : Quad α} (hp : proper e) : (edges e).Nodup := by
  simp [proper] at hp
  simp [edges]; grind

theorem linear_shadow (nd : E.Nodup) (hp : ∀ e ∈ E, proper e)
    (unique : ∀ e ∈ E, ∀ e' ∈ E, ∀ p ∈ edges e, p ∈ edges e' → e = e') :
    (E.flatMap edges).Nodup := by
  induction E with
  | nil => simp
  | cons e E ih =>
    obtain ⟨he,nd⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons, List.nodup_append]
    have hin : ∀ x ∈ E, x ∈ e::E := fun _ h => List.mem_cons_of_mem _ h
    have hem : e ∈ e::E := by simp
    refine ⟨own_pairs (hp e hem), ih nd (fun x hx => hp _ (hin _ hx))
      (fun x hx y hy => unique x (hin _ hx) y (hin _ hy)), ?_⟩
    intro p hp' p' hpp' h
    subst p'
    obtain ⟨x,hx,hp''⟩ := List.mem_flatMap.mp hpp'
    exact he ((unique e hem x (hin _ hx) p hp' hp'').symm ▸ hx)

theorem all_endpoints {e : Quad α} (h : e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V) :
    ∀ p ∈ edges e, p.1 ∈ V ∧ p.2 ∈ V := by
  simp [edges,h.1,h.2.1,h.2.2.1,h.2.2.2]

/-- Properties required before a residual set or blocks have even been chosen.
Z indexes individual irreducible curves, not arbitrary unions.  The extend
obstruction asks for a factor cover of *one* failed span. -/
structure Geometry (V : List α) (places : List ω) (G : ω → α → α → Nat)
    (Z : β → α → Prop) (k D H : Nat) where
  key : α → Nat
  keyInj : ∀ a ∈ V, ∀ b ∈ V, key a = key b → a = b
  close : ∀ w ∈ places, Close V (G w)
  pairHeight : ∀ a ∈ V, ∀ b ∈ V, mass places (fun w => G w a b) ≤ 2*H
  indep : List α → Prop
  perm : ∀ {u t}, List.Perm u t → (indep u ↔ indep t)
  pair : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → indep [a,b]
  factor : ∀ t, (∀ x ∈ t, x ∈ V) → t.length < k+2 → indep t →
     ∃ J : List β, J.length ≤ D ∧ ∀ a ∈ V, ¬indep (a::t) → ∃ j ∈ J, Z j a
  loss : List α → ω → Nat
  globalLoss : ∀ t, (∀ x ∈ t, x ∈ V) → t.length = k+2 → indep t →
    mass places (loss t) ≤ (k+2)*D*H
  rows : ∀ t, (∀ x ∈ t, x ∈ V) → t.length = k+2 → indep t → ∀ w ∈ places,
    ∀ pick, DisjointRows t pick →
    mass t (fun a => mass t (fun b => if pick a b then G w a b else 0)) ≤ loss t w
  interpolate : ∀ j, D^2 < pop V (Z j) → ∃ f : ω → α → Nat,
    (∀ w ∈ places, ∀ a ∈ V, ∀ b ∈ V, Z j a → ¬Z j b → G w a b ≤ f w b) ∧
    (∀ b ∈ V, mass places (fun w => f w b) ≤ (k+2+1)*D*H)

def row_restrict (g : Geometry V places G Z k D H) (hD : 0 < D)
    (sub : ∀ x ∈ S, x ∈ V) (small : ∀ j, D^4*pop S (Z j) ≤ V.length) :
    RowData S places G k (V.length / D^3) D H where
  key := g.key
  keyInj := fun a ha b hb => g.keyInj a (sub _ ha) b (sub _ hb)
  indep := g.indep
  perm := g.perm
  pair := fun a ha b hb => g.pair a (sub _ ha) b (sub _ hb)
  extend := by
    intro t ht hl hi
    obtain ⟨J,hj,hcov⟩ := g.factor t (fun x hx => sub _ (ht x hx)) hl hi
    exact union_small (P:=fun a => ¬g.indep (a::t)) hD small hj
      (fun a ha => hcov a (sub _ ha))
  loss := g.loss
  globalLoss := fun t ht => g.globalLoss t (fun x hx => sub _ (ht x hx))
  rows := fun t ht => g.rows t (fun x hx => sub _ (ht x hx))

/-- Arithmetic dispersion on original four-mark records.  No residual
configuration, block list, average estimate or sampling lemma is an input. -/
theorem quad_AD (g : Geometry V places G Z k D H) (M N : Nat) (hD : 2 ≤ D)
    (ht : 336*M*N ≤ D) (hm : 2*(k+2) = (D+1)*(D+2)) (hn : D^10 ≤ V.length)
    (nv : V.Nodup) (ne : E.Nodup)
    (properE : ∀ e ∈ E, proper e)
    (vertices : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    (unique : ∀ e ∈ E, ∀ e' ∈ E, ∀ p ∈ edges e, p ∈ edges e' → e = e')
    (dense : V.length^2 ≤ M * E.length)
    (curve : ∀ j, pop E (doubleZero (Z j)) ≤ V.length^2 / D^5)
    (support : ∀ w ∈ places, pop E (fun e => 0 < cost mode (G w) e) ≤ V.length^2 / D^21) :
    N * totalCost mode places G E ≤ E.length * H := by
  have hd : 0 < D := by omega
  obtain ⟨S,J,ns,sub,cover,size,big,small⟩ := peel V nv Z V.length (D^4)
  have hj : J.length ≤ D^4 :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_right _ _) size)
        (Nat.lt_of_lt_of_le (Nat.pow_pos hd) hn)
  have hEval : ∀ j, ∃ f : ω → α → Nat, j ∈ J →
      (∀ w ∈ places, ∀ a ∈ V, ∀ b ∈ V, Z j a → ¬Z j b → G w a b ≤ f w b) ∧
      (∀ b ∈ V, mass places (fun w => f w b) ≤ (k+2+1)*D*H) := by
    intro j
    by_cases h : j ∈ J
    · have hmore : D^2 < pop V (Z j) := by
        apply Nat.lt_of_not_ge
        intro hbad
        have h' := Nat.mul_le_mul_left (D^4) hbad
        rw [← Nat.pow_add] at h'
        exact Nat.not_lt_of_ge (Nat.le_trans h' (Nat.le_trans
          (Nat.pow_le_pow_right hd (show 4+2 ≤ 10 by decide)) hn)) (big j h)
      obtain ⟨f,hf⟩ := g.interpolate j hmore
      exact ⟨f,fun _ => hf⟩
    · exact ⟨fun _ _ => 0,fun hj' => False.elim (h hj')⟩
  obtain ⟨A,hA⟩ := Classical.axiomOfChoice hEval
  let d : ADData V S E places G J Z A mode k D H (V.length^2/D^5) (V.length^2/D^21) :=
    ⟨nv,ns,sub,cover,fun e he => all_endpoints (vertices e he),
      linear_shadow ne properE unique, g.close, g.pairHeight,
      fun j hj' => (hA j hj').1,fun j hj' => (hA j hj').2,
      fun j _ => curve j,support⟩
  exact epsilon_AD d (row_restrict g hd sub small) M N hD ht hm hn hj
    (Nat.mul_div_le _ _) (Nat.mul_div_le _ _) dense


end
end CapAD101
#print axioms CapAD101.quad_AD
#print axioms CapAD101.epsilon_AD
#print axioms CapAD101.finite_AD
#print axioms CapAD101.determinant_gain
#print axioms CapAD101.local_split
#print axioms CapAD101.pay_mark

