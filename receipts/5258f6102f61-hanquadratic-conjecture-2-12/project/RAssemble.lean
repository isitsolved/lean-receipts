import RWalk
-- Share the automatically generated equations for the row table with the initial-state checks.
import RBridgePrefix
import RPolyAZ
import RPolyB
import RPolyRim
import Mathlib.Tactic.IntervalCases

/-! Propagation through a row. The corner tests also give the bounds
on the parameter passed from one row to the next. -/
namespace BinaryHan.Two.Cert

def basic (i : Row) : Prop :=
  -1 < unitR i.ul ∧ -1 < unitR i.tl ∧ 0 < unitR i.yl + unitR i.zl ∧
  -2 < unitR i.zl ∧ 0 < unitR i.ml + unitR i.zl ∧ B (unitR i.mh) (unitR i.zh) < 3

set_option maxHeartbeats 2000000 in
theorem basics {i : ℕ} (h : i < 16) : basic (row i) := by
  interval_cases i <;> norm_num [basic,row,unitR,B]

set_option maxHeartbeats 2000000 in
theorem send {i j : ℕ} (h : Adj i j) :
    unitR (row j).ql ≤ B (unitR (row i).ml) (unitR (row i).zl) ∧
    B (unitR (row i).mh) (unitR (row i).zh) ≤ unitR (row j).qh := by
  unfold Adj at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [row,unitR,B]

private theorem ends {l h : ℤ} {x : ℝ} :
    Span l h x ↔ unitR l ≤ x ∧ x ≤ unitR h := by
  unfold Span unitR
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem assemble (hr : ∀ i : ℕ, i < 16 →
    Bounds (row i) (row (left i)) (row (left i + 1))) : Certified := by
  intro i hi s r hs hp
  obtain ⟨a,z,b⟩ := hr i hi
  obtain ⟨hu,ht,hyz,hz,hmz,hq⟩ := basics hi
  have fa : InA (row i) s.u s.y := ⟨hs.1,hs.2.1,hs.2.2.1⟩
  have fb : InB (row i) s.t s.z := hs.2.2.2
  obtain ⟨hp',hpy,hm,ae⟩ := insideA a hp (rimA fa)
  have mm : Span (row i).ml (row i).mh (M s r) := hm
  have zz := fb.2.2.1
  obtain ⟨_,be,ao⟩ := insideZ z zz mm
  obtain ⟨hd,bo⟩ := insideB b hz hmz hq zz mm (fun _ _ => insideB_iff) (rimB hz fb)
  obtain ⟨zl,zh⟩ := ends.mp zz
  obtain ⟨ml,mh⟩ := ends.mp mm
  have hmz' : 0 < M s r+s.z := by linarith only [hmz,ml,zl]
  have up : Q s r ≤ B (unitR (row i).mh) (unitR (row i).zh) := Bmono hmz' mh zh
  refine ⟨⟨?_,?_,?_,?_,hp',hpy,hmz',lt_of_le_of_lt up hq,hd⟩,
    ⟨ae.1,ae.2.1,ae.2.2,be⟩,⟨ao.1,ao.2.1,ao.2.2,bo⟩,?_⟩
  · linarith only [hu,(ends.mp fa.1).1]
  · linarith only [ht,(ends.mp fb.1).1]
  · linarith only [hyz,(ends.mp fa.2.1).1,zl]
  · linarith only [hz,zl]
  · intro j hj
    obtain ⟨l,h⟩ := send hj
    exact ends.mpr ⟨l.trans (Bmono hmz ml zl), up.trans h⟩

end BinaryHan.Two.Cert
