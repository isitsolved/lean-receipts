import N18.Triple.Sample
import N18.Triple.Single
import N18.Triple.Rows

/-! # Conversion of both integer charges to real bounds -/
namespace N18.Triple
open Quadrature Coupled Finset
noncomputable section
set_option maxHeartbeats 1000000

def Cut.Valid (d : Cut) :=
  180000000 ≤ d.c ∧ d.a ≤ dim ∧
  d.v.1+d.v.2.1+d.v.2.2 = d.a ∧ d.v.1 ≤ weights.1 ∧
    d.v.2.1 ≤ weights.2.1 ∧ d.v.2.2 ≤ weights.2.2

theorem Cut.mass_eq {d : Cut} (h : d.Valid) : mass (scaled d.v) = val d.a := by
  rw [← h.2.2.1,val_add,val_add]
  simp [mass,Fin.sum_univ_succ,scaled,coords,add_assoc]

def floorAt (d : Cut) (p : Point) := p.1 * 21000000000000000000 * d.c
def shift (d : Cut) (p : Point) := d.a * (d.c-180000000) * (p.1*21000000000)
def axial (t p : Point) := t.1 * 21000000000000000000 * p.1
def radialArg (d : Cut) (t p : Point) := t.2 * (p.2*d.s*21)
def readout (d : Cut) (p : Point) := sample d.v d.b p.1 law.first law.rest

def addend (r : Rule) (t : Point) :=
  fee r.query (2*r.n) (t.1*21000000000000000000) t.2

theorem addend_eq (r : Rule) (d : Cut) (t p : Point) :
    addend r t (atom law (2*r.n) d p) =
    r.single (floorAt d p) ((readout d p).1+shift d p) (floorAt d p) (axial t p) (radialArg d t p) +
    r.single (floorAt d p) (floorAt d p+(readout d p).2) (shift d p) (axial t p) (radialArg d t p) := by
  let H := floorAt d p
  let V := (readout d p).1+shift d p
  let S := (readout d p).2
  let A := shift d p
  let f := pay r.query (2*r.n) (axial t p) (radialArg d t p)
  change 2*r.n*((H+H-V)+(A-S))+f (H+(V-(H+H)))+f (H+(S-A)) =
    (2*r.n*(H+H-V)+f (H+(V-(H+H)))) +
    (2*r.n*(H+A-(H+S))+f (H+((H+S)-(H+A))))
  rw [Nat.add_sub_add_left,Nat.add_sub_add_left]
  ring

theorem shift_eq {d : Cut} (hd : d.Valid) (p : Point) :
    (shift d p:ℝ) = unit*(mass (scaled d.v)*(val d.c-0.18)*val p.1) := by
  rw [Cut.mass_eq hd,shift,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hd.1]
  norm_num [unit,val,dim,Exact.read]
  ring

theorem threshold_eq {d : Cut} (hd : d.Valid) {p : Point} (hp : p.1 ≤ dim) :
    (↑((readout d p).1+shift d p:ℕ):ℝ) - (floorAt d p:ℝ) =
        unit * north (val d.c) (scaled d.v) (scaled d.b) (val p.1) ∧
    (↑(floorAt d p+(readout d p).2:ℕ):ℝ) - (shift d p:ℝ) =
        unit * south (val d.c) (scaled d.v) (val p.1) := by
  obtain ⟨hl,hr⟩ := sample_means d.v d.b hp
  have h : (floorAt d p:ℝ) = unit*(val d.c*val p.1) := by
    norm_num [unit,val,dim,Exact.read,floorAt]
    ring
  simp only [readout,Nat.cast_add,hl,hr,h,shift_eq hd,north,south]
  constructor <;> ring

theorem atom_bound {r : Rule} (h : Certified r) {d : Cut} (hd : d.Valid) (t : Point)
    {p : Point} (hp : p.1 ≤ dim) :
    (unit:ℝ)*row h.grid (val d.c) (scaled d.v) (scaled d.b)
      (val d.s) (val t.1) (val t.2) (val p.1) (val p.2) ≤
    (addend r t (atom law (2*r.n) d p):ℝ) := by
  obtain ⟨hn,hs⟩ := threshold_eq hd hp
  have hh : (floorAt d p:ℝ) = unit*(val d.c*val p.1) := by
    norm_num [unit,val,dim,Exact.read,floorAt]
    ring
  have hx : (axial t p:ℝ) = unit*(val t.1*val p.1) := by
    norm_num [unit,val,dim,Exact.read,axial]
    ring
  let y := fun i => val d.s*val t.2*h.grid.Y i*val p.2
  have hb (i) : (radialArg d t p:ℝ)*h.y i = unit*y i := by
    norm_num [unit,val,dim,Exact.read,Certified.grid,y,radialArg]
    ring
  rw [addend_eq,Nat.cast_add,row]
  simp only [both,sum_add_distrib,mul_add]
  exact add_le_add (single_scaled h _ _ _ _ _ hh hn.le hx hb)
    (single_scaled h _ _ _ _ _ hh hs.le hx hb)

#print axioms atom_bound
end
end N18.Triple
