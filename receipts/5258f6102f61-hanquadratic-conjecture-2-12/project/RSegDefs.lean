import RBern

/-! Endpoints and line segments on the common rational grid. -/
namespace BinaryHan.Two.Cert

structure Pt where
  x : ℤ
  y : ℤ

noncomputable def xW (p q : Pt) (w : Weights) : ℝ :=
  (C1.mk p.x q.x).atW w / 48000000
noncomputable def yW (p q : Pt) (w : Weights) : ℝ :=
  (C1.mk p.y q.y).atW w / 48000000

def path (g : Pt → Pt → Bool) (p : Pt) (v : List Pt) (q : Pt) : Bool :=
  match v with
  | [] => g p q
  | a :: l => g p a && path g a l q

def Holds (g : Pt → Pt → Bool) (F : ℝ → ℝ → Prop) : Prop :=
  ∀ p q : Pt, g p q = true → ∀ w : Weights, F (xW p q w) (yW p q w)

def gap (f : Face) (p : Pt) : ℤ := f.a*p.x+f.b*p.y-480*f.d

/-- The two witnesses cut off the two exterior rays. -/
def covers (l : List Face) (f : Face) (p : Pt) (v : List Pt) (q : Pt) : Bool :=
  decide (gap f p = 0) && decide (gap f q = 0) &&
  v.all (fun x => decide (gap f x = 0)) &&
  l.any (fun u => decide (gap u p ≤ 0) && decide (gap u p < gap u q)) &&
  l.any (fun u => decide (gap u q ≤ 0) && decide (gap u q < gap u p)) &&
  decide (f.a ≠ 0 ∨ f.b ≠ 0)

end BinaryHan.Two.Cert
