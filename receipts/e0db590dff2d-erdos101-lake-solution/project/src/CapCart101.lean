import CapSlopeOrder101

/-!
# Finite rectangle accounting for four role pools

Each pair of role footprints is a packing of disjoint rectangles. This
module records exact finite averages, including their quantitative closeness
to the parent product average when almost all pairs are covered.
-/

namespace CapCart101
open Lean.Grind CapRank101 CapWide101
noncomputable section
open Classical
set_option maxHeartbeats 1100000
variable {V H W R : Type} [Field R]


theorem unroll (L : List H) (F : H → List V) (f : V → R) :
    mass (L.flatMap F) f = mass L (fun z => mass (F z) f) := by
  induction L with
  | nil => simp [mass]
  | cons a L ih => rw [List.flatMap_cons,mass_append,ih,mass_cons]

theorem unroll_nd {L : List H} {F : H → List V} (hn : L.Nodup)
    (hf : ∀ z∈L, (F z).Nodup)
    (hd : ∀ z∈L, ∀ w∈L, ∀ a∈F z, a∈F w → z=w) :
    (L.flatMap F).Nodup := by
  induction L with
  | nil => simp
  | cons z L ih =>
    obtain ⟨hz,hn⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hf z List.mem_cons_self,ih hn (fun _ h => hf _ (by simp [h]))
      (fun _ h _ h' => hd _ (by simp [h]) _ (by simp [h'])),?_⟩
    rintro a ha b hb rfl
    obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp hb
    have he := hd _ List.mem_cons_self w (by simp [hw]) _ ha h
    exact hz (he.symm ▸ hw)

theorem cart_iff (s t : List V) (p : V × V) :
    p∈cart s t ↔ p.1∈s ∧ p.2∈t := by
  rcases p with ⟨a,b⟩
  constructor
  · intro he
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp he
    obtain ⟨x,hx,e⟩ := List.mem_map.mp h
    grind
  · exact fun h => cart_mem h.1 h.2

theorem cart_nd {a b : List V} (ha : a.Nodup) (hb : b.Nodup) :
    (cart a b).Nodup := by
  unfold cart
  apply unroll_nd hb
  · intro y _
    induction a with
    | nil => simp
    | cons x a ih =>
      obtain ⟨hx,ha⟩ := List.nodup_cons.mp ha
      exact List.nodup_cons.mpr ⟨by simp [hx],ih ha⟩
  · intro u _ v _ p hp hp'
    obtain ⟨x,_,h⟩ := List.mem_map.mp hp
    obtain ⟨y,_,h'⟩ := List.mem_map.mp hp'
    grind

def vol (R : Type) [Field R] (s : List V) := cnt R s.length
def avg (s : List V) (f : V → R) := mass s f*(vol R s)⁻¹
def wt (R : Type) [Field R] (s t : List V) := vol R t*(vol R s)⁻¹
def pair (s t : List V) (f : V × V → R) := mass (cart s t) f*((vol R s)⁻¹*(vol R t)⁻¹)

theorem mass_one (R : Type) [Field R] (s : List V) :
    mass s (fun _ => (1:R))=vol R s := by rw [mass_const];unfold vol;grind

theorem cart_total (R : Type) [Field R] (s t : List V) :
    mass (cart s t) (fun _ => (1:R)) = vol R s*vol R t := by
  rw [mass_cart]
  simp only [mass_one,mass_const]
  unfold vol
  grind

theorem avg_unit (s : List V) (f : V → R) : avg s f=mass s f*(vol R s)⁻¹ := rfl

theorem pair_product (s t : List V) (f g : V → R) :
    pair s t (fun p => f p.1*g p.2)=avg s f*avg t g := by
  unfold pair avg
  rw [mass_cart]
  simp only [mass_mul_right,mass_mul]
  grind

theorem pair_sub (s t : List V) (f g : V × V → R) :
    pair s t (fun p => f p-g p)=pair s t f-pair s t g := by
  unfold pair
  rw [mass_sub]
  grind

theorem pair_add (s t : List V) (f g : V × V → R) :
    pair s t (fun p => f p+g p)=pair s t f+pair s t g := by
  unfold pair
  rw [mass_add]
  grind

theorem pair_mul (s t : List V) (a : R) (f : V × V → R) :
    pair s t (fun p => a*f p)=a*pair s t f := by
  unfold pair
  rw [mass_mul]
  grind

structure Slice (H V : Type) where
  pool : List V
  cell : H → List V

def Slice.frac (R : Type) [Field R] (A : Slice H V) (z : H) := wt R A.pool (A.cell z)

structure Sound (L : List H) (A : Slice H V) : Prop where
  positive : 0<A.pool.length
  nd : A.pool.Nodup
  sub : ∀ z∈L, (A.cell z).Sublist A.pool
  live : ∀ z∈L, 0<(A.cell z).length

def Packs (L : List H) (A B : Slice H V) :=
  ∀ z∈L, ∀ w∈L, ∀ x∈A.cell z, x∈A.cell w → ∀ y∈B.cell z, y∈B.cell w → z=w

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
  {L : List H} {A B : Slice H V} {s t : List V}

theorem vol_pos (h : 0<s.length) : 0<vol R s := cnt_pos h

theorem inv_pos {x : R} (h : 0<x) : 0<x⁻¹ := by
  have he := Field.mul_inv_cancel (by grind : x≠0)
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : x⁻¹≤0) (by grind : 0≤x)
  grind

theorem avg_const (hs : 0<s.length) (x : R) : avg s (fun _ => x)=x := by
  have hp := vol_pos (R:=R) hs
  have he := Field.mul_inv_cancel (by grind : vol R s≠0)
  rw [avg,mass_const]
  unfold vol at *
  grind

theorem pair_const (hs : 0<s.length) (ht : 0<t.length) (x : R) :
    pair s t (fun _ => x)=x := by
  have hh := pair_product s t (fun _ => x) (fun _ => 1)
  rw [avg_const hs,avg_const ht] at hh
  simpa only [Semiring.mul_one] using hh

theorem pair_le (hs : 0<s.length) (ht : 0<t.length) {f g : V × V → R}
    (h : ∀ x∈s, ∀ y∈t, f (x,y) ≤ g (x,y)) : pair s t f ≤ pair s t g := by
  have h₁ := OrderedRing.mul_pos (inv_pos (vol_pos (R:=R) hs)) (inv_pos (vol_pos (R:=R) ht))
  apply OrderedRing.mul_le_mul_of_nonneg_right _ (by grind : 0≤(vol R s)⁻¹*(vol R t)⁻¹)
  apply mass_le
  rintro ⟨x,y⟩ hm
  obtain ⟨ha,hb⟩ := (cart_iff _ _ _).mp hm
  exact h x ha y hb

theorem avg_le (hs : 0<s.length) {f g : V → R} (h : ∀ x∈s, f x ≤ g x) :
    avg s f ≤ avg s g := by
  have hi := inv_pos (vol_pos (R:=R) hs)
  exact OrderedRing.mul_le_mul_of_nonneg_right (mass_le _ h) (by grind : 0≤(vol R s)⁻¹)

theorem avg_range (hs : 0<s.length) {f : V → R} (h : ∀ x, 0≤f x ∧ f x≤1) :
    0≤avg s f ∧ avg s f≤1 := by
  have h₁ := avg_le hs (f:=fun _ => 0) (fun x _ => (h x).1)
  have h₂ := avg_le hs (g:=fun _ => 1) (fun x _ => (h x).2)
  rw [avg_const hs] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem pair_range (hs : 0<s.length) (ht : 0<t.length) {f : V × V → R}
    (h : ∀ x, 0≤f x ∧ f x≤1) : 0≤pair s t f ∧ pair s t f≤1 := by
  have h₁ := pair_le hs ht (f:=fun _ => 0) (g:=f) (fun x _ y _ => (h (x,y)).1)
  have h₂ := pair_le hs ht (f:=f) (g:=fun _ => 1) (fun x _ y _ => (h (x,y)).2)
  rw [pair_const hs ht] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem wt_expand (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (h : 0<s.length) (t : List V) :
    wt R s t*vol R s=vol R t := by
  have hp := vol_pos (R:=R) h
  have he := Field.mul_inv_cancel (by grind : vol R s ≠ 0)
  unfold wt
  grind

theorem Sound.frac (h : Sound L A) {z : H} (hz : z∈L) :
    0<A.frac R z ∧ A.frac R z≤1 := by
  have hp := vol_pos (R:=R) h.positive
  have hu := inv_pos hp
  have hx := vol_pos (R:=R) (h.live z hz)
  have hs : vol R (A.cell z) ≤ vol R A.pool := cnt_mono (h.sub z hz).length_le
  have he := Field.mul_inv_cancel (by grind : vol R A.pool≠0)
  have := OrderedRing.mul_le_mul_of_nonneg_right hs (by grind : 0≤(vol R A.pool)⁻¹)
  exact ⟨OrderedRing.mul_pos hx hu,by unfold Slice.frac wt;grind⟩

theorem absorb (ha : Sound L A) (hb : Sound L B) (z : H) (hz : z∈L)
    (f : V × V → R) : A.frac R z*B.frac R z*pair (A.cell z) (B.cell z) f =
      mass (cart (A.cell z) (B.cell z)) f*((vol R A.pool)⁻¹*(vol R B.pool)⁻¹) := by
  have h₁ := vol_pos (R:=R) (ha.live z hz)
  have h₂ := vol_pos (R:=R) (hb.live z hz)
  have h₃ := Field.mul_inv_cancel (by grind : vol R (A.cell z)≠0)
  have h₄ := Field.mul_inv_cancel (by grind : vol R (B.cell z)≠0)
  unfold Slice.frac wt pair
  grind

theorem packed (hn : L.Nodup) (ha : Sound L A) (hb : Sound L B) (hd : Packs L A B)
    {f : V × V → R} (hf : ∀ p, 0≤f p) :
    mass L (fun z => A.frac R z*B.frac R z*pair (A.cell z) (B.cell z) f) ≤
      pair A.pool B.pool f := by
  let Z := fun z => cart (A.cell z) (B.cell z)
  have hc : (L.flatMap Z).Nodup := by
    apply unroll_nd hn (fun z h => cart_nd (ha.nd.sublist (ha.sub z h)) (hb.nd.sublist (hb.sub z h)))
    intro z hz w hw p hp hp'
    obtain ⟨h₁,h₂⟩ := (cart_iff _ _ _).mp hp
    obtain ⟨h₃,h₄⟩ := (cart_iff _ _ _).mp hp'
    exact hd z hz w hw _ h₁ h₃ _ h₂ h₄
  have hs : ∀ p ∈ L.flatMap Z, p∈cart A.pool B.pool := by
    intro p hp
    obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp hp
    obtain ⟨h₁,h₂⟩ := (cart_iff _ _ _).mp h
    exact (cart_iff _ _ _).mpr ⟨(ha.sub z hz).subset h₁,(hb.sub z hz).subset h₂⟩
  have h₅ := mass_inj _ _ (fun p => p) f hf hc hs (fun _ _ _ _ h => h)
  have h₆ := OrderedRing.mul_pos (inv_pos (vol_pos (R:=R) ha.positive))
    (inv_pos (vol_pos (R:=R) hb.positive))
  rw [mass_congr L (fun z h => absorb ha hb z h f),mass_mul_right,←unroll]
  exact OrderedRing.mul_le_mul_of_nonneg_right h₅ (by grind)

theorem pack_sum (hn : L.Nodup) (ha : Sound L A) (hb : Sound L B) (hd : Packs L A B) :
    mass L (fun z => A.frac R z*B.frac R z) ≤ 1 := by
  have hh := packed hn ha hb hd (f:=fun _ => (1:R)) (fun _ => by grind)
  rw [pair_const ha.positive hb.positive] at hh
  have h (z : H) (hz : z∈L) : A.frac R z*B.frac R z*pair (A.cell z) (B.cell z) (fun _ => 1)=
      A.frac R z*B.frac R z := by rw [pair_const (ha.live z hz) (hb.live z hz)];grind
  rw [mass_congr L h] at hh
  exact hh

end
end CapCart101

#print axioms CapCart101.packed
#print axioms CapCart101.pack_sum

