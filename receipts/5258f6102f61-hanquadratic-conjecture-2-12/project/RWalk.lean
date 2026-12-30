import RSegCover
import RSegTest

/-! A list of certified paths, one for each defining half-plane. -/
namespace BinaryHan.Two.Cert

structure Plan where
  p : Pt
  mid : List Pt
  q : Pt

def walk (g : Pt → Pt → Bool) (l : List Face) : List Face → List Plan → Bool
  | [], [] => true
  | f :: fs, a :: as => covers l f a.p a.mid a.q && path g a.p a.mid a.q && walk g l fs as
  | _, _ => false

theorem walk_face {g : Pt → Pt → Bool} {F : ℝ → ℝ → Prop} (hs : Holds g F)
    {l v : List Face} {ps : List Plan} (hw : walk g l v ps = true)
    {x y : ℝ} (hi : Inside l x y) {f : Face} (hf : f ∈ v) (he : unitR f.d = f.val x y) :
    F x y := by
  induction v generalizing ps with
  | nil => contradiction
  | cons b l' ih =>
    cases ps with
    | nil => contradiction
    | cons a rest =>
      rw [walk, Bool.and_eq_true] at hw
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hold_face hs a.p a.mid a.q hw.1 hi he
      · exact ih hw.2 hf

def Bounds (i e o : Row) : Prop := EdgeA i e ∧ EndZ i e o ∧ EdgeB i o

theorem check (i e o : Row) (a : List Plan) (v : List Pt) (b : List Plan)
    (ha : walk (gA i e) (faceA i) (faceA i) a = true)
    (hz : path (gZ i e o) ⟨480*i.zl,0⟩ v ⟨480*i.zh,0⟩ = true)
    (hb : walk (gB i o) (faceB i) (faceB i) b = true) :
    Bounds i e o := by
  refine ⟨?_,?_,?_⟩
  · rintro y u ⟨hi, f, hf, he⟩
    exact walk_face holdsA ha hi hf he
  · intro z h
    obtain ⟨_,hr⟩ := hold_z holdsZ i.zl i.zh v hz h
    exact hr
  · rintro z t ⟨hi, f, hf, he⟩
    exact walk_face holdsB hb hi hf he

end BinaryHan.Two.Cert
