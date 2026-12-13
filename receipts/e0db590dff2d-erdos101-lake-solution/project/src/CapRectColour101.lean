import CapRectDescent101

/- Make every within-role affine label injective by a single
simultaneous four-colour restriction. The transferred cap is uniform
over field, carrier and identity types and over support restrictions. -/
namespace CapPacking101
open Lean.Grind Classical CapRank101 CapCart101 CapLedger101
open CapWide101 (cnt cnt_zero cnt_succ cnt_mul cnt_add cnt_mono cnt_pos
  uniform_exists mass_const)
open Lean.Grind.OrderedRing (mul_nonneg mul_pos mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right mul_lt_mul_of_pos_left mul_lt_mul_of_pos_right)
noncomputable section
set_option maxHeartbeats 1300000
variable {F V H I R : Type} [Field F] [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {L : List H} {A B C D : Slice H V} {w u : H → R} {t p κ : R}
  {a b : List V} {f g : V → R}

open CapChart101 (Role)
open CapBall101 (Four Family)
open CapBinary101 (choose sub_choose mem_choose)
open CapAffineProject101 (Pattern)
variable {s : List V} {E r : List I} {q : I → Four V} {j k : Role}
  {role : V → Role} {x y : V → F} {e : I}

variable {m n α β d d' G G' : R} {X Y : Role → R}

open CapProjectionIX101 (mul_both cancel_left)
open CapSector101 (Plane Rect hereditary)
open CapBinary101 (mass_partition)
variable {Z : List (F × F)} {z : F × F} {wC : F × F → R}

variable {S K : R}

open CapLabels101 (slack)
open CapWide101 (Accumulates mul_cnt)
variable {cap : R → R → R} {π : Plane F R} {c : R × R}

abbrev Code := (Nat × Nat) × (Nat × Nat)
variable {M : Nat}


def codes (M : Nat) : List Code :=
  let l := cart (List.range M) (List.range M)
  cart l l

theorem codes_nd (M : Nat) : (codes M).Nodup :=
  cart_nd (cart_nd List.nodup_range List.nodup_range) (cart_nd List.nodup_range List.nodup_range)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem codes_size (R : Type) [Field R] (M : Nat) :
    vol R (codes M)=(cnt R M*cnt R M)*(cnt R M*cnt R M) := by
  have aux : vol R (cart (List.range M) (List.range M))=cnt R M*cnt R M := by
    rw [←mass_one,cart_total,vol,List.length_range]
  unfold codes
  rw [←mass_one,cart_total,aux]

theorem codes_pos (hm : 0<M) : 0<vol R (codes M) := by
  rw [codes_size]
  have h := cnt_pos (R:=R) hm
  exact mul_pos (mul_pos h h) (mul_pos h h)

theorem max_row (e : L≠[]) (f : H → R) : ∃ a∈L, ∀ b∈L, f b≤f a := by
  induction L with
  | nil => exact False.elim (e rfl)
  | cons a t ih =>
    by_cases ht : t=[]
    · subst t
      exact ⟨a,List.mem_cons_self,fun b hb => by rw [List.mem_singleton.mp hb]; exact Std.le_refl _⟩
    obtain ⟨b,hb,h⟩ := ih ht
    by_cases hc : f a≤f b
    · refine ⟨b,List.mem_cons_of_mem a hb,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hc
      exact h _ hx
    refine ⟨a,List.mem_cons_self,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Std.le_refl _
    exact Std.le_trans (h _ hx) (by grind)

theorem biggest (f : I → H) (hL : L.Nodup) (he : E.Nodup) (ne : E≠[])
    (all : ∀ i∈E, f i∈L) :
    ∃ r : List I, r.Sublist E ∧ vol R E≤vol R L*vol R r ∧
      ∀ i∈r, ∀ j∈r, f i=f j := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
  let n := fun z => vol R (choose E (fun e => f e=z))
  obtain ⟨z,_,h⟩ := max_row (List.ne_nil_of_mem (all i hi)) n
  have hm := mass_le L (f:=n) (g:=fun _ => n z) h
  have hlen := CapAD101.length_sub (t:=choose E (fun e => f e∈L)) he
    (fun _ hx => (mem_choose _ _).mpr ⟨hx,all _ hx⟩)
  have sub := sub_choose E (fun e => f e∈L)
  unfold n at hm
  rw [row_vol _ _ _ _ hL he,sub.eq_of_length (Nat.le_antisymm sub.length_le hlen),mass_const] at hm
  exact ⟨_,sub_choose _ _,hm,fun _ hx _ hy =>
    (((mem_choose _ _).mp hx).2).trans (((mem_choose _ _).mp hy).2).symm⟩


def fibre (s : List V) (E : List I) (q : I → Four V) (x y : V → F) (j : Role) (a : V) :=
  choose (act s E q j) (fun b => label x y j b=label x y j a)

def colour (s : List V) (E : List I) (q : I → Four V) (x y : V → F) (j : Role) (a : V) :=
  (fibre s E q x y j a).idxOf a

theorem colour_lt {a : V} (x y : V → F) (ha : a∈act s E q j) :
    colour s E q x y j a < (fibre s E q x y j a).length :=
  List.idxOf_lt_length_of_mem ((mem_choose _ _).mpr ⟨ha,rfl⟩)

theorem colour_one {a b : V} (ha : a∈act s E q j) (hb : b∈act s E q j)
    (eq : label x y j a=label x y j b)
    (hc : colour s E q x y j a = colour s E q x y j b) : a=b := by
  have he : fibre s E q x y j a=fibre s E q x y j b := by unfold fibre; rw [eq]
  have h₁ := colour_lt x y ha
  have h₂ := colour_lt x y hb
  unfold colour at h₁ h₂ hc
  rw [he] at h₁ hc
  have h₃ := congrArg (fun k : Nat => (fibre s E q x y j b)[k]?) hc
  simp only [List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,
    List.getElem_idxOf h₁,List.getElem_idxOf h₂,Option.some.injEq] at h₃
  exact h₃

def tag (s : List V) (E : List I) (q : I → Four V) (x y : V → F) (i : I) : Code :=
  let r := fun j => colour s E q x y j (slot q j i)
  ((r .A,r .B),(r .C,r .D))

theorem tag_eq {i k : I} (he : tag s E q x y i=tag s E q x y k) (j : Role) :
    colour s E q x y j (slot q j i)=colour s E q x y j (slot q j k) := by
  obtain ⟨hab,hcd⟩ := Prod.mk.inj he
  cases j
  · exact (Prod.mk.inj hab).1
  · exact (Prod.mk.inj hab).2
  · exact (Prod.mk.inj hcd).1
  exact (Prod.mk.inj hcd).2

def InjectiveLabels (s : List V) (E : List I) (q : I → Four V) (x y : V → F) :=
  ∀ j, ∀ a∈act s E q j, ∀ b∈act s E q j, label x y j a=label x y j b → a=b

theorem thin_labels (fam : Family s E q) (ne : E≠[]) (hf : boundedFibres s E q x y K)
    (size : K≤cnt R M) :
    ∃ r : List I, r.Sublist E ∧ vol R E≤vol R (codes M)*vol R r ∧ InjectiveLabels s r q x y := by
  have ok (i : I) (hi : i∈E) (j : Role) :
      colour s E q x y j (slot q j i)∈List.range M := by
    have ha := slot_act fam hi j
    have hl := CapProjectionIX101.cnt_reflect (Std.le_trans (hf j _ ha) size)
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le (colour_lt x y ha) hl)
  obtain ⟨r,sub,he,h⟩ := biggest (R:=R) (tag s E q x y) (codes_nd M) fam.ids ne
    (fun i hi => cart_mem (cart_mem (ok i hi .A) (ok i hi .B)) (cart_mem (ok i hi .C) (ok i hi .D)))
  refine ⟨r,sub,he,?_⟩
  intro j a ha b hb eq
  apply colour_one (restrict_act sub q s j ha) (restrict_act sub q s j hb) eq
  obtain ⟨i,hi,rfl⟩ := act_slot ha
  obtain ⟨k,hk,rfl⟩ := act_slot hb
  exact tag_eq (h _ hi _ hk) j


def ClearAt (cap : R → R) (s : List V) (E : List I) (q : I → Four V) (x : V → F) :=
  ∀ {r : List I}, r.Sublist E → ∀ {y : V → F} {g d b : R},
    (∀ i∈r, CapAffineSplit101.Incides x y (q i)) →
    InjectiveLabels s r q x y → Gauge (vol R r) (profile R s r q) g d →
    0<b → b≤d → vol R r≤cap b

theorem round_cap (acc : Accumulates R) :
    ∃ C : R → Nat, ∀ k, 0<k → 0<C k ∧ k≤cnt R (C k) := by
  have aux (k : R) : ∃ n : Nat, 0<k → 0<n ∧ k≤cnt R n := by
    by_cases hk : 0<k
    · obtain ⟨n,hn⟩ := acc k⁻¹ (inv_pos hk)
      rw [←mul_cnt] at hn
      have h := mul_le_mul_of_nonneg_left hn (Std.le_of_lt hk)
      rw [show k*(k⁻¹*cnt R n)=cnt R n by grind] at h
      exact ⟨n+1,fun _ => ⟨by omega,by rw [cnt_succ]; grind⟩⟩
    exact ⟨0,fun h => False.elim (hk h)⟩
  exact ⟨fun k => Classical.choose (aux k),fun k => Classical.choose_spec (aux k)⟩

def inflated (C : R → Nat) (cap : R → R) (b K : R) :=
  let P := vol R (codes (C K))
  P*cap (b*P⁻¹)

theorem Gauge.thin (h : Gauge m X G d) (h' : Gauge n Y G' d')
    (hd : β≤d) (hp : 0<β) (hc : 0<K) (hm : m≤K*n) (hg : G'≤G) : β*K⁻¹≤d' := by
  have he := mul_both (Std.le_of_lt hp) (Std.le_of_lt h'.pos) hd hg
  rw [h.eqn] at he
  apply cancel_left h'.pos
  apply cancel_left hc
  rw [show K*(G'*(β*K⁻¹))=β*G' by grind,show G'*d'=n by have := h'.eqn; grind]
  exact Std.le_trans he hm

theorem clear_terminal (root : PositiveRoots R) {C : R → Nat}
    (hc : ∀ k, 0<k → 0<C k ∧ k≤cnt R (C k)) {cap : R → R}
    (hs : s.Nodup) (pat : Pattern s E q role x) (h : ClearAt cap s E q x) :
    TerminalAt (inflated C cap) s E q x := by
  intro l sub y g d K b inc fib hg hk hb hd
  have pat' := hereditary pat sub
  obtain ⟨r,hr,hm,hf⟩ := thin_labels pat'.family hg.nonempty fib (hc K hk).2
  have hp : 0<vol R (codes (C K)) := codes_pos (hc K hk).1
  have hn : r≠[] := by
    intro he
    have := hg.live
    rw [he,show vol R ([] : List I)=0 from cnt_zero] at hm
    grind
  obtain ⟨g',d',hg'⟩ := make_gauge root (hereditary pat' hr) hn
  have hl := hg'.toScale.mono hg.toScale (restrict_profile R hs hr q)
  have hd' := hg.thin hg' hd hb hp hm hl
  have hx := h (hr.trans sub) (fun _ hi => inc _ (hr.subset hi)) hf hg'
    (mul_pos hb (inv_pos hp)) hd'
  exact Std.le_trans hm (mul_le_mul_of_nonneg_left hx (Std.le_of_lt hp))


theorem injective_reduction (root : PositiveRoots R) (acc : Accumulates R)
    (cap : R → R) {B : Nat} (hb : 0<B) :
    ∃ N : Nat, 0<N ∧ ∀ {F V I : Type} [Field F] {s : List V} {E : List I} {q : I → Four V}
      {role : V → Role} {x : V → F}, Plane F R →
      s.Nodup → N≤s.length → Pattern s E q role x →
      ClearAt cap s E q x → B*E.length<s.length^2 := by
  obtain ⟨C,hc⟩ := round_cap acc
  obtain ⟨N,hN,bd⟩ := pattern_small root acc (inflated C cap) hb
  exact ⟨N,hN,fun π hs hn pat term => bd π hs hn pat (clear_terminal root hc hs pat term)⟩

end
end CapPacking101
#print axioms CapPacking101.thin_labels
#print axioms CapPacking101.clear_terminal
#print axioms CapPacking101.injective_reduction
