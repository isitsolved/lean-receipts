import Bound
import Switch
namespace FL

structure Palette (c : Seq) : Prop where
  inc : Strict c
  pos : ∀ a ∈ c, 0 < a

def rebuild (c p y : Seq) := glue (readBack c y) (outside c p)
def flip (c g p : Seq) := rebuild c p (reflect (roof c g p) (coords c p))

variable {c g p q y : Seq}

theorem feasible (hc : Palette c) (hg : Weak g) (hp : Path g p) :
    Gates c g (outside c p) (coords c p) := by
  apply (gates_iff hc.inc hg hp.inc hp.size ?_).mpr hp.below
  intro b hb
  have a := (dom_iff hg hp.inc hp.size).mp hp.below b hb
  have d := ranks c p (b+1)
  have l := rank_le (inside c p) (b+1)
  omega

@[simp] theorem coords_len (c p : Seq) : (coords c p).length = (inside c p).length :=
  pack_len _ _

theorem roof_good (hc : Palette c) (hg : Weak g) (hp : Path g p) :
    Gates c g (outside c p) (roof c g p) ∧ Fits 0 (roof c g p) (coords c p) := by
  have h := feasible hc hg hp
  simpa only [roof,coords_len] using And.intro (cap_good h) (fits_cap h)

theorem restore (hc : Palette c) (hp : Strict p) :
    rebuild c p (coords c p) = p := by
  rw [rebuild,coords,(encode hc.inc (select c hp)).2,recover _ hp]

theorem realize (hc : Palette c) (hg : Weak g) (hp : Path g p)
    (hy : Fits 0 (roof c g p) y) :
    Path g (rebuild c p y) ∧ outside c (rebuild c p y) = outside c p ∧
    coords c (rebuild c p y) = y ∧ roof c g (rebuild c p y) = roof c g p := by
  have gy := under (roof_good hc hg hp).1 hy
  obtain ⟨sel,eq⟩ := decode hc.inc gy.code
  obtain ⟨st,a,b⟩ := split_glue hp.inc sel
  let r := rebuild c p y
  have ra : inside c r = readBack c y := a
  have rb : outside c r = outside c p := b
  have rc : coords c r = y := by rw [coords,ra,eq]
  have rl : (inside c r).length = (inside c p).length := by
    rw [ra,read_len,(fits_iff ..).mp hy |>.2.1,roof,cap_len]
  have gl : r.length = g.length := by
    have e := lengths c r
    rw [rl,rb] at e
    have a' := lengths c p
    have b' := hp.size
    omega
  have vi : ∀ z ∈ g, rank g (z+1) ≤ rank (outside c r) (z+1) + (inside c r).length := by
    rw [rb,rl]
    intro z hz
    have v := (dom_iff hg hp.inc hp.size).mp hp.below z hz
    have u := ranks c p (z+1)
    have t := rank_le (inside c p) (z+1)
    omega
  refine ⟨⟨st,?_,gl,(gates_iff hc.inc hg st gl vi).mp ?_⟩,rb,rc,?_⟩
  · intro x m
    by_cases w : x ∈ c
    · exact hc.pos _ w
    · have h : x ∈ outside c r := outside_iff.mpr ⟨m,w⟩
      rw [rb] at h; exact hp.pos _ (outside_iff.mp h).1
  · change Gates c g (outside c r) (coords c r)
    rw [rb,rc]; exact gy
  · change roof c g r = _
    rw [roof,rb,rl]; rfl

theorem same_roof (hp : Path g p) (hq : Path g q) (e : outside c q = outside c p) :
    roof c g q = roof c g p := by
  have a := lengths c q
  rw [e,hq.size] at a
  have b := lengths c p
  rw [hp.size] at b
  rw [roof,e,show (inside c q).length = (inside c p).length by omega]
  rfl

theorem fiber (hc : Palette c) (hg : Weak g) (hp : Path g p) :
    Path g (flip c g p) ∧ outside c (flip c g p) = outside c p ∧
    flip c g (flip c g p) = p ∧
    run c (flip c g p) = ret c g p ∧ ret c g (flip c g p) = run c p := by
  obtain ⟨a,b⟩ := roof_good hc hg hp
  obtain ⟨w,r,s,t⟩ := reflect_ok
    ((rise_iff ..).mpr ⟨a.1,fun _ _ => Nat.zero_le _⟩) b
  obtain ⟨f,o,h,l⟩ := realize hc hg hp w
  unfold flip
  refine ⟨f,o,?_,?_,?_⟩
  · rw [l,h,r]
    rw [rebuild,o]
    exact restore hc hp.inc
  · rw [run,h]; exact s
  · rw [ret,h,l]; exact t

theorem maximum (hc : Palette c) (hg : Weak g) (hp : Path g p) :
    (∃ q, Path g q ∧ outside c q = outside c p ∧ coords c q = roof c g p) ∧
    ∀ q, Path g q → outside c q = outside c p → Fits 0 (roof c g p) (coords c q) := by
  have a := (roof_good hc hg hp).1
  have f : Fits 0 (roof c g p) (roof c g p) :=
    (fits_iff ..).mpr ⟨(rise_iff ..).mpr ⟨a.1,fun _ _ => Nat.zero_le _⟩,rfl,
      fun _ _ => Nat.le_refl _⟩
  obtain ⟨w,b,d,_⟩ := realize hc hg hp f
  refine ⟨⟨_,w,b,d⟩,?_⟩
  intro q hq e
  rw [← same_roof hp hq e]
  exact (roof_good hc hg hq).2
end FL
