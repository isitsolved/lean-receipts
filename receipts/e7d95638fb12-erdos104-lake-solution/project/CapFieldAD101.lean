import CapADScale101
import CapDetField101

namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1600000

variable {F α ι ω β : Type} [Field F]
  {V : List α} {X : α → ι → F} {P : List ω} {v : ω → Place F}
  {h : ω → α → Int} {G : ω → α → α → Nat} {H d D k : Nat}

theorem mass_cast (s : List α) (f : α → Nat) :
    (mass s f : Int) = zsum s (fun a => (f a : Int)) := by
  induction s <;> simp_all

theorem zcomm (s : List α) (t : List ι) (f : α → ι → Int) :
    zsum s (fun a => zsum t (fun b => f a b)) = zsum t (fun b => zsum s (fun a => f a b)) := by
  induction s with
  | nil => simp [zsum_zero]
  | cons a s ih => simp only [zsum_cons,zsum_add,ih]

theorem zconst (s : List α) (c : Int) : zsum s (fun _ => c) = s.length * c := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [zsum_cons,ih,List.length_cons,Int.natCast_add,Int.add_mul]; simp; omega

theorem zcongr {s : List α} {f g : α → Int} (h : ∀ a ∈ s, f a = g a) :
    zsum s f = zsum s g := by unfold zsum; rw [List.map_congr_left h]

theorem idx_unique (V : List α) (a : α) (ha : a ∈ V) (b : α) (hb : b ∈ V)
    (he : V.idxOf a = V.idxOf b) : a = b := by
  have h₁ := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have h₂ := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  rw [←h₁,←h₂]
  congr 1

/-- h is the minimum coordinate order (signed), G the shifted minimum
wedge order on distinct points. reg is the ring integral off P, where P
includes all coordinate support.  We require only the indicated consequence
of the product formula for that ring. -/
structure Points (V : List α) (X : α → ι → F) (P : List ω) (v : ω → Place F)
    (h : ω → α → Int) (G : ω → α → α → Nat) (H : Nat) where
  reg : Regular F
  coords : ∀ a ∈ V, ∀ i, reg.ok (X a i)
  formula : ∀ z : F, reg.ok z → z ≠ 0 → zsum P (fun w => (v w).ord z) ≤ 0
  height : ∀ a ∈ V, -(H:Int) ≤ zsum P (fun w => h w a)
  separate : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → ∃ i j, wedge (X a) (X b) i j ≠ 0
  coord : ∀ w ∈ P, ∀ a ∈ V, ∀ i, At (v w) (X a i) (h w a)
  pivot : ∀ w ∈ P, ∀ a ∈ V, ∃ i, X a i ≠ 0 ∧ (v w).ord (X a i) = h w a
  diag : ∀ w ∈ P, ∀ a ∈ V, G w a a = 0
  lower : ∀ w ∈ P, ∀ a ∈ V, ∀ b ∈ V, ∀ i j,
    At (v w) (wedge (X a) (X b) i j) ((G w a b : Int) + h w a + h w b)
  attain : ∀ w ∈ P, ∀ a ∈ V, ∀ b ∈ V, a ≠ b → ∃ i j,
    wedge (X a) (X b) i j ≠ 0 ∧
    (v w).ord (wedge (X a) (X b) i j) = (G w a b : Int) + h w a + h w b

variable (p : Points V X P v h G H)

theorem Points.close (p : Points V X P v h G H) (w : ω) (hw : w ∈ P) : Close V (G w) := by
  have flip : ∀ a ∈ V, ∀ b ∈ V, G w b a ≤ G w a b := by
    intro a ha b hb
    by_cases he : a = b
    · subst b; exact Nat.le_refl _
    obtain ⟨i,j,hn,hv⟩ := p.attain w hw a ha b hb he
    have h' := (p.lower w hw b hb a ha i j).neg
    rw [show -(wedge (X b) (X a) i j) = wedge (X a) (X b) i j by unfold wedge; grind] at h'
    have ht := h'.resolve_left hn
    omega
  refine ⟨fun a ha b hb => Nat.le_antisymm (flip b hb a ha) (flip a ha b hb),p.diag w hw,?_⟩
  intro a ha b hb c hc hn t h₁ h₂
  obtain ⟨i,j,hne,he⟩ := p.attain w hw a ha c hc hn
  have h' := wedge_triangle (v w) (X a) (X b) (X c) (g:=(t:Int))
    (p.coord w hw a ha) (p.coord w hw c hc) (p.pivot w hw b hb)
    (fun u z => (p.lower w hw b hb a ha u z).lower (by omega))
    (fun u z => (p.lower w hw b hb c hc u z).lower (by omega)) i j
  have ht := h'.resolve_left hne
  omega

theorem Points.sumG (p : Points V X P v h G H) (a : α) (ha : a ∈ V) (b : α) (hb : b ∈ V) :
    mass P (fun w => G w a b) ≤ 2*H := by
  by_cases he : a = b
  · subst b
    rw [mass_zero (fun w hw => p.diag w hw a ha)]
    exact Nat.zero_le _
  obtain ⟨i,j,hn⟩ := p.separate a ha b hb he
  have hreg : p.reg.ok (wedge (X a) (X b) i j) :=
    p.reg.sub (p.reg.mul (p.coords a ha i) (p.coords b hb j))
      (p.reg.mul (p.coords a ha j) (p.coords b hb i))
  have h' := zsum_mono (s:=P) (fun w hw => (p.lower w hw a ha b hb i j).resolve_left hn)
  rw [zsum_add,zsum_add,←mass_cast] at h'
  have h0 := p.formula _ hreg hn
  have h1 := p.height a ha
  have h2 := p.height b hb
  omega


def ev (M : Table ι d) (X : α → ι → F) (a : α) := liftRow M (X a)
def determinant (M : Table ι d) (X : α → ι → F) (s : List α) :=
  det M.cols (s.map (ev M X))
def loss (M : Table ι d) (X : α → ι → F) (v : ω → Place F) (h : ω → α → Int)
    (s : List α) (w : ω) :=
  if determinant M X s = 0 then 0
  else ((v w).ord (determinant M X s) - (d:Int) * zsum s (h w)).toNat

theorem ord_D (p : Points V X P v h G H) (M : Table ι d) {s : List α}
    (hs : ∀ a ∈ s, a ∈ V) {w : ω} (hw : w ∈ P) :
    At (v w) (determinant M X s) ((d:Int)*zsum s (h w)) := by
  rw [←zsum_mul]
  exact det_at s (ev M X) _ (fun a ha => lift_at M _ _ (p.coord w hw _ (hs a ha)))

theorem loss_exact (p : Points V X P v h G H) (M : Table ι d) {s : List α}
    (hs : ∀ a ∈ s, a ∈ V) (hn : determinant M X s ≠ 0) {w : ω} (hw : w ∈ P) :
    (loss M X v h s w : Int) = (v w).ord (determinant M X s) - (d:Int) * zsum s (h w) := by
  rw [loss,if_neg hn]
  exact Int.toNat_of_nonneg (Int.sub_nonneg.mpr ((ord_D p M hs hw).resolve_left hn))

theorem det_reg (p : Points V X P v h G H) (M : Table ι d) {s : List α}
    (hs : ∀ a ∈ s, a ∈ V) : p.reg.ok (determinant M X s) := by
  apply p.reg.det s (ev M X)
  intro a ha i _
  exact p.reg.word _ _ (p.coords a (hs _ ha))

theorem sum_loss (p : Points V X P v h G H) (M : Table ι d) {s : List α}
    (hs : ∀ a ∈ s, a ∈ V) :
    mass P (loss M X v h s) ≤ s.length*d*H := by
  by_cases hn : determinant M X s = 0
  · rw [mass_zero (by intro w _; simp [loss,hn])]
    exact Nat.zero_le _
  have hsum := p.formula _ (det_reg p M hs) hn
  have he := zsum_mono (s:=s) (fun a ha => p.height a (hs a ha))
  rw [zconst,zcomm] at he
  have hmul := Int.mul_le_mul_of_nonneg_left he (Int.natCast_nonneg d)
  change (d:Int) * ((s.length:Int) * (-(H:Int))) ≤ (d:Int) * zsum P (fun w => zsum s (h w)) at hmul
  apply Int.ofNat_le.mp
  rw [mass_cast,zcongr (fun _ hw => loss_exact p M hs hn hw),zsum_sub,zsum_mul]
  rw [Int.natCast_mul,Int.natCast_mul]
  have heq : (s.length:Int) * d * H = -((d:Int)*((s.length:Int)*(-(H:Int)))) := by grind
  rw [heq]
  omega

/-- Cost of evaluating a curve with fixed interpolation rows t at b.  The
alternate determinant with b replaced by the zero a is exactly zero. -/
theorem curve_local (p : Points V X P v h G H) (M : Table ι d) {s : List α}
    (hs : ∀ x ∈ s, x ∈ V) {a b : α} (ha : a ∈ V) (hb : b ∈ V)
    (ha0 : determinant M X (a::s) = 0) (hbn : determinant M X (b::s) ≠ 0)
    {w : ω} (hw : w ∈ P) :
    G w a b ≤ loss M X v h (b::s) w := by
  have hs' : ∀ x ∈ b::s, x ∈ V := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · exact hs _ hx
  obtain ⟨c,hc⟩ := lift_replace M (v w) (X b) (X a) (p.coord w hw b hb)
    (p.coord w hw a ha) (p.lower w hw b hb a ha) (p.pivot w hw a ha)
  let row := replaceRow (ev M X b) (ev M X a) c
  have hswap : det M.cols (row::s.map (ev M X)) = determinant M X (b::s) := by
    have he := det_linear M.cols [] (s.map (ev M X)) (ev M X b) (ev M X a) c
    change det M.cols (row::s.map (ev M X)) = determinant M X (b::s) -
        c * determinant M X (a::s) at he
    rw [ha0] at he
    rw [he]
    grind
  let b₀ : Option α → Int
    | none => (G w b a:Int) + (d:Int)*h w b
    | some x => (d:Int)*h w x
  let R : Option α → Row F
    | none => row
    | some x => ev M X x
  have hrow : ∀ x ∈ (none :: s.map some), ∀ i ∈ M.cols, At (v w) (R x i) (b₀ x) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hc
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      exact lift_at M _ _ (p.coord w hw _ (hs u hu))
  have hdet := det_at _ _ _ hrow
  have emap : (s.map some).map R = s.map (ev M X) := by rw [List.map_map]; rfl
  have esum : zsum (s.map some) b₀ = (d:Int)*zsum s (h w) := by
    rw [←zsum_mul]
    unfold zsum; rw [List.map_map]; rfl
  rw [List.map_cons,emap,show R none = row by rfl,hswap,zsum_cons,esum] at hdet
  have hlow := hdet.resolve_left hbn
  change (G w b a:Int)+(d:Int)*h w b+(d:Int)*zsum s (h w) ≤ _ at hlow
  apply Int.ofNat_le.mp
  rw [loss_exact p M hs' hbn hw,zsum_cons,Int.mul_add,(p.close w hw).sym a ha b hb]
  omega


theorem mass_one {s : List α} (nd : s.Nodup) {a : α} (ha : a ∈ s)
    {f : α → Nat} (hz : ∀ b ∈ s, b ≠ a → f b = 0) :
    mass s f = f a := by
  rw [mass_perm (List.perm_cons_erase ha),mass_cons,mass_zero (s:=s.erase a) (by
    intro b hb
    exact hz b (List.mem_of_mem_erase hb) (fun h => nd.not_mem_erase (h ▸ hb)))]
  omega

def charge (s : List α) (pick : α → α → Prop) (g : α → α → Nat) (a : α) :=
  mass s (fun b => if pick a b then g a b else 0)

theorem pick_row (p : Points V X P v h G H) (M : Table ι d)
    {s : List α} (hs : ∀ x ∈ s, x ∈ V) (ns : s.Nodup)
    {w : ω} (hw : w ∈ P) {pick : α → α → Prop} (hr : DisjointRows s pick)
    (a : α) :
    ∃ y : Row F,
      ((∀ b, ¬pick a b) → y = ev M X a) ∧
      (y = ev M X a ∨ ∃ b, pick a b ∧ ∃ c, y = replaceRow (ev M X a) (ev M X b) c) ∧
      (a ∈ s → ∀ i ∈ M.cols, At (v w) (y i)
        ((charge s pick (G w) a : Int) + (d:Int)*h w a)) := by
  by_cases hb : ∃ b, pick a b
  · obtain ⟨b,hb⟩ := hb
    obtain ⟨ha',hb'⟩ := hr.members hb
    have h₁ := hs a ha'
    have h₂ := hs b hb'
    obtain ⟨c,hc⟩ := lift_replace M (v w) (X a) (X b) (p.coord w hw _ h₁)
      (p.coord w hw _ h₂) (p.lower w hw a h₁ b h₂) (p.pivot w hw b h₂)
    refine ⟨replaceRow (ev M X a) (ev M X b) c,fun hn => False.elim (hn b hb),
      Or.inr ⟨b,hb,c,rfl⟩,?_⟩
    intro _
    have he : charge s pick (G w) a = G w a b := by
      unfold charge
      rw [mass_one ns hb' (by
        intro u _ hu; exact if_neg fun hp => hu (hr.source hp hb)),if_pos hb]
    rw [he]
    exact hc
  · have hz : charge s pick (G w) a = 0 := mass_zero fun b _ => if_neg fun hp => hb ⟨b,hp⟩
    refine ⟨ev M X a,fun _ => rfl,Or.inl rfl,?_⟩
    intro ha
    simp only [hz,Int.natCast_zero,Int.zero_add]
    exact lift_at _ _ _ (p.coord w hw _ (hs _ ha))

variable [IsCharP F 0]

theorem matching_loss (p : Points V X P v h G H) (M : Table ι d)
    {s : List α} (hs : ∀ x ∈ s, x ∈ V) (hn : determinant M X s ≠ 0)
    {w : ω} (hw : w ∈ P) {pick : α → α → Prop} (hr : DisjointRows s pick) :
    mass s (charge s pick (G w)) ≤ loss M X v h s w := by
  have ns := det_nodup (C:=M.cols) (s:=s) (R:=ev M X) hn
  obtain ⟨T,ht⟩ := Classical.axiomOfChoice (pick_row p M hs ns hw hr)
  have he : det M.cols (s.map T) = determinant M X s := by
    apply det_displace M.cols (ev M X) T
    intro a _
    rcases (ht a).2.1 with he | ⟨b,hb,c,he⟩
    · exact Or.inl he
    · exact Or.inr ⟨b,(hr.members hb).2,fun e => hr.separate hb (e.symm ▸ hb),
        (ht b).1 (fun _ hc => hr.separate hb hc),c,he⟩
  have hdet := det_at s T _ (fun a ha => (ht a).2.2 ha)
  rw [he,zsum_add,zsum_mul,←mass_cast] at hdet
  have h0 := hdet.resolve_left hn
  apply Int.ofNat_le.mp
  rw [loss_exact p M hs hn hw]
  omega


variable {Z : β → α → Prop}

/-- Algebraic-geometric part, distinct from the valuation argument.
The first field is the irreducible factor cover for one nonzero homogeneous
polynomial. The second is a Bézout interpolation rank certificate: enough
points on an irreducible degree-d curve make the degree-d evaluation kernel
one-dimensional; the zero test is a bordered determinant. -/
structure CurveData (V : List α) (X : α → ι → F) (Z : β → α → Prop)
    (M : Table ι D) : Prop where
  factors : ∀ t : List (Row F), t.length+1 = M.cols.length →
    (∃ y, det M.cols (y::t) ≠ 0) →
    ∃ J : List β, J.length ≤ D ∧
      ∀ a ∈ V, det M.cols (ev M X a::t) = 0 → ∃ j ∈ J, Z j a
  rank : ∀ j, D^2 < pop V (Z j) →
    ∃ d ≤ D, ∃ B : Table ι d, ∃ t : List α,
      t.length+1 ≤ M.cols.length ∧ (∀ x ∈ t, x ∈ V) ∧
      ∀ a ∈ V, Z j a ↔ determinant B X (a::t) = 0

def geometry (p : Points V X P v h G H) (M : Table ι D) (hM : Rich M)
    (hm : M.cols.length = k+2) (c : CurveData V X Z M) :
    Geometry V P G Z k D H where
  key := fun x => V.idxOf x
  keyInj := idx_unique V
  close := p.close
  pairHeight := p.sumG
  indep := independent M.cols (ev M X)
  perm := fun hp => independent_perm hp
  pair := fun a ha b hb hne => lift_pair_independent hM (p.separate a ha b hb hne)
  factor := by
    intro s _ hl hi
    obtain ⟨t,ht,hy,hzero⟩ := completion_cut hi (by rw [hm]; exact hl)
    obtain ⟨J,hj,hcover⟩ := c.factors t ht hy
    exact ⟨J,hj,fun a ha hnot => hcover a ha (hzero a hnot)⟩
  loss := loss M X v h
  globalLoss := by
    intro s hs hl _
    have hsum := sum_loss p M hs
    rw [hl] at hsum
    exact hsum
  rows := by
    intro s hs hl hi w hw _ hr
    have hn : determinant M X s ≠ 0 := independent_full hi (by rw [hl,hm])
    exact matching_loss p M hs hn hw hr
  interpolate := by
    intro j hj
    obtain ⟨d,hd,B,t,ht,hv,hz⟩ := c.rank j hj
    refine ⟨fun w b => loss B X v h (b::t) w,?_,?_⟩
    · intro w hw a ha b hb hza hzb
      exact curve_local p B hv ha hb ((hz a ha).mp hza) (fun h0 => hzb ((hz b hb).mpr h0)) hw
    · intro b hb
      have ht' : ∀ x ∈ b::t, x ∈ V := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · exact hv x hx
      apply Nat.le_trans (sum_loss p B ht')
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by rw [List.length_cons]; omega) hd)


/-- The arithmetic dispersion estimate for a finite valued-field realization.
Unlike quad_AD, this requires no assumption on indep, determinant losses,
one-step extensions, valuation matching, triangle, or mixed-pair payments. -/
theorem field_AD (p : Points V X P v h G H) (T : Table ι D) (hT : Rich T)
    (htab : T.cols.length = k+2) (c : CurveData V X Z T) {E : List (Quad α)} {mode : Mode}
    (M N : Nat) (hD : 2 ≤ D) (ht : 336*M*N ≤ D) (hm : 2*(k+2) = (D+1)*(D+2))
    (hn : D^10 ≤ V.length) (nv : V.Nodup) (ne : E.Nodup)
    (properE : ∀ e ∈ E, proper e)
    (vertices : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    (unique : ∀ e ∈ E, ∀ e' ∈ E, ∀ pair ∈ edges e, pair ∈ edges e' → e = e')
    (dense : V.length^2 ≤ M * E.length)
    (curve : ∀ j, pop E (doubleZero (Z j)) ≤ V.length^2 / D^5)
    (support : ∀ w ∈ P, pop E (fun e => 0 < cost mode (G w) e) ≤ V.length^2 / D^21) :
    N * totalCost mode P G E ≤ E.length * H :=
  quad_AD (geometry p T hT htab c) M N hD ht hm hn nv ne properE vertices unique dense curve support

end
end CapVal101
#print axioms CapVal101.field_AD
#print axioms CapVal101.geometry
#print axioms CapVal101.matching_loss
#print axioms CapVal101.curve_local
#print axioms CapVal101.sum_loss
#print axioms CapVal101.Points.sumG

