import CapSite101
import CapRound101
/-!
# Exact integer units for the half-open plane

An elementary floor on the ordered ground field.  Its uniqueness fixes all
boundary conventions, including on the negative side of the root.
-/
namespace CapInteger101
open Lean.Grind CapChart101 CapBinary101 CapProjection101 CapWide101
  CapRich101 CapRound101 CapSquare101
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {x y : R} {i j : Int} {m n : Nat}

def emb (R : Type) [Field R] (i : Int) := cnt R i.toNat-cnt R (-i).toNat

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem emb_nat (m : Nat) : emb R (m:Int) = cnt R m := by
  unfold emb
  rw [show (m:Int).toNat=m by omega,show (-(m:Int)).toNat=0 by omega,cnt_zero]
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem emb_add (i j : Int) : emb R (i+j) = emb R i + emb R j := by
  have hx : (i+j).toNat+(-i).toNat+(-j).toNat=(-(i+j)).toNat+i.toNat+j.toNat := by omega
  have := congrArg (cnt R) hx
  simp only [cnt_add] at this
  unfold emb
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem emb_next (i : Int) : emb R (i+1) = emb R i+1 := by
  rw [emb_add,show (1:Int)=((1:Nat):Int) by rfl,emb_nat,cnt_succ,cnt_zero]
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem emb_minus (m n : Nat) : emb R ((m:Int)-n) = cnt R m-cnt R n := by
  have hx := emb_add (R:=R) ((m:Int)-n) n
  rw [show (m:Int)-n+n=m by omega,emb_nat,emb_nat] at hx
  grind

theorem emb_le : emb R i ≤ emb R j ↔ i≤j := by
  unfold emb
  constructor
  · intro h
    have hu : cnt R (i.toNat+(-j).toNat) ≤ cnt R (j.toNat+(-i).toNat) := by
      rw [cnt_add,cnt_add]
      grind
    have := nat_le hu
    omega
  intro h
  have hu := cnt_mono (R:=R) (by omega : i.toNat+(-j).toNat ≤ j.toNat+(-i).toNat)
  rw [cnt_add,cnt_add] at hu
  grind

def UnitAt (i : Int) (x : R) := emb R i ≤ x ∧ x < emb R i+1

theorem unit_exists (ha : Accumulates R) (x : R) : ∃ i:Int, UnitAt i x := by
  obtain ⟨m,hm⟩ := exists_upper ha (-x)
  obtain ⟨n,hn⟩ := exists_upper ha (x+cnt R m)
  induction n with
  | zero =>
    refine ⟨(0:Nat)-(m:Int),?_⟩
    unfold UnitAt
    rw [emb_minus,cnt_zero]
    rw [cnt_zero] at hn
    grind
  | succ n ih =>
    by_cases h : x+cnt R m ≤ cnt R n
    · exact ih h
    rw [cnt_succ] at hn
    by_cases he : x+cnt R m = cnt R n+1
    · refine ⟨(n+1:Nat)-(m:Int),?_⟩
      unfold UnitAt
      rw [emb_minus,cnt_succ]
      grind
    refine ⟨(n:Int)-(m:Int),?_⟩
    unfold UnitAt
    rw [emb_minus]
    grind

def index (x : R) : Int := if h : ∃ i:Int, UnitAt i x then Classical.choose h else 0

theorem assigned (ha : Accumulates R) (x : R) : UnitAt (index x) x := by
  have h := unit_exists ha x
  rw [index,dif_pos h]
  exact Classical.choose_spec h

theorem unit_le (hi : UnitAt i x) (hj : UnitAt j y) (h : x≤y) : i≤j := by
  by_cases hn : i≤j
  · exact hn
  have hu := (emb_le (R:=R)).mpr (by omega : j+1≤i)
  rw [emb_next] at hu
  unfold UnitAt at *
  grind

theorem assigned_iff (ha : Accumulates R) : index x=i ↔ UnitAt i x := by
  have ht := assigned ha x
  constructor
  · rintro rfl
    exact ht
  intro h
  have := unit_le ht h (by grind)
  have := unit_le h ht (by grind)
  omega

theorem raised (hi : UnitAt i x) (n : Nat) : UnitAt (i+n) (x+cnt R n) := by
  unfold UnitAt at *
  rw [emb_add,emb_nat]
  grind

theorem close (ha : Accumulates R) (h : Box (cnt R n) (x-y)) :
    index y - n ≤ index x ∧ index x ≤ index y + n := by
  have h₁ := assigned ha x
  have h₂ := assigned ha y
  unfold Box at h
  have h₃ := unit_le h₂ (raised h₁ n) (by grind)
  have h₄ := unit_le h₁ (raised h₂ n) (by grind)
  omega

theorem close_one (ha : Accumulates R) (h : Box 1 (x-y)) :
    index y - 1 ≤ index x ∧ index x ≤ index y + 1 := by
  have ht : cnt R 1=1 := by rw [cnt_succ,cnt_zero];grind
  exact close (n:=1) ha (by rw [ht];exact h)

theorem index_nat (ha : Accumulates R) (hl : cnt R n≤x) (hh : x<cnt R n+1) :
    index x=n := by
  rw [assigned_iff ha,UnitAt,emb_nat]
  exact ⟨hl,hh⟩

theorem index_range (ha : Accumulates R) (hl : 0≤x) (hh : x<cnt R n) :
    0≤index x ∧ index x<n := by
  have hx := assigned ha x
  have h₀ : UnitAt 0 (0:R) := by
    unfold UnitAt emb
    rw [show (0:Int).toNat=0 by rfl,show (-(0:Int)).toNat=0 by rfl,cnt_zero]
    grind
  have h₁ := unit_le h₀ hx hl
  by_cases h₂ : index x<n
  · exact ⟨h₁,h₂⟩
  have hu := (emb_le (R:=R)).mpr (by omega : (n:Int)≤index x)
  rw [emb_nat] at hu
  unfold UnitAt at *
  grind

def pixel (u : R×R) : Site := (index u.1,index u.2)

def tick (t y : R) (j : Int) : Site := (j,index (y-emb R j*t))

theorem next (ha : Accumulates R) {t : R} (ht : Box 1 t) (y : R) (j : Int) :
    tick t y (j+1) ∈ square (tick t y j) 2 := by
  have h := close_one (x:=y-emb R (j+1)*t) (y:=y-emb R j*t) ha (by
    rw [emb_next]
    unfold Box at *
    grind)
  rw [mem_square]
  dsimp only [tick]
  omega

theorem owns (ha : Accumulates R) {t : R} {u : R×R}
    (ht : Box 1 t) (hu : y=u.1*t+u.2) :
    tick t y (pixel u).1 ∈ square (pixel u) 2 := by
  have hx := assigned ha u.1
  have hd : Box 1 (u.1-emb R (index u.1)) := by unfold UnitAt Box at *;grind
  have hm := box_mul hd ht
  have h := close_one (x:=y-emb R (index u.1)*t) (y:=u.2) ha (by
    unfold Box at *
    grind)
  rw [mem_square]
  dsimp only [tick,pixel]
  omega

end
end CapInteger101
