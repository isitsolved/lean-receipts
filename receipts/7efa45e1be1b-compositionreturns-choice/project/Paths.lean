import Ceiling
namespace FL

/-- Heights of all east steps, virtual step first. -/
structure Boundary (b : Seq) : Prop where
  mono : Weak b
  first : val b 0 = 1

def Bounded (b s : Seq) := Fits 1 b s
def widths (s : Seq) := (split s).1
def floors (s : Seq) := (split s).2
def other (c s : Seq) := outside c (floors s)
def start (c s : Seq) := run c (floors s)
def returns (c b s : Seq) := ret c (sample b (widths s)) (floors s)
def transform (c b s : Seq) :=
  expand (widths s) (flip c (sample b (widths s)) (floors s))

variable {b s c : Seq}

theorem first_one (hb : Boundary b) (h : Bounded b s) : val s 0 = 1 := by
  cases b with
  | nil => have := hb.first; simp [val] at this
  | cons a bs =>
    cases s with
    | nil => simp [Bounded,Fits] at h
    | cons x xs =>
      have : a = 1 := hb.first
      simp only [Bounded,Fits] at h
      rw [at_zero]; omega

structure Data (b s : Seq) : Prop where
  pos : Positive (widths s)
  size : (widths s).sum = b.length
  ok : Path (sample b (widths s)) (floors s)
  restore : expand (widths s) (floors s) = s

theorem data_of (hb : Boundary b) (h : Bounded b s) : Data b s := by
  rw [Bounded,fits_iff,rise_iff] at h
  obtain ⟨pl,st,le,ex,mem⟩ :=
    split_ok (l:=widths s) (p:=floors s) h.1.1 rfl
  have e := (expansion le).1
  rw [ex,h.2.1] at e
  refine ⟨pl,e.symm,⟨st,fun a m => h.1.2 a (mem a m),?_,?_⟩,ex⟩
  · rw [sample_len]; exact le
  · apply (sample_iff hb.mono pl e.symm le).mp
    rw [ex]; exact h.2.2

theorem make_path {l p : Seq} (hb : Boundary b) (pl : Positive l) (e : l.sum = b.length)
    (hp : Path (sample b l) p) :
    Bounded b (expand l p) ∧ widths (expand l p) = l ∧ floors (expand l p) = p := by
  have le := hp.size
  rw [sample_len] at le
  obtain ⟨l',m⟩ := expansion le
  rw [Bounded,fits_iff,rise_iff,widths,floors,split_expand pl hp.inc le]
  exact ⟨⟨⟨expand_weak le hp.inc,fun x h => hp.pos x (m x h)⟩,l'.trans e,
    (sample_iff hb.mono pl e le).mpr hp.below⟩,rfl,rfl⟩

theorem symmetry (hc : Palette c) (hb : Boundary b) (h : Bounded b s) :
    Bounded b (transform c b s) ∧
    widths (transform c b s) = widths s ∧ other c (transform c b s) = other c s ∧
    transform c b (transform c b s) = s ∧
    start c (transform c b s) = returns c b s ∧ returns c b (transform c b s) = start c s := by
  have a := data_of hb h
  obtain ⟨ok,o,r,f,g⟩ := fiber hc (sample_ok hb.mono a.pos a.size).1 a.ok
  obtain ⟨w,t,u⟩ := make_path hb a.pos a.size ok
  have eq : floors (transform c b s) = flip c (sample b (widths s)) (floors s) := u
  have len : widths (transform c b s) = widths s := t
  refine ⟨w,t,?_,?_,?_,?_⟩
  · rw [other,eq]; exact o
  · rw [transform,len,eq,r]; exact a.restore
  · rw [start,eq]; exact f
  · rw [returns,len,eq]; exact g

def sumsFrom (a : Nat) : Seq → Seq
  | [] => []
  | n::ns => (a+n) :: sumsFrom (a+n) ns

def sums := sumsFrom 0

theorem sums_ok {l : Seq} (pl : Positive l) (a : Nat) :
    Strict (sumsFrom a l) ∧ ∀ x ∈ sumsFrom a l, a < x := by
  induction l generalizing a with
  | nil => simp [sumsFrom,Strict]
  | cons n ns ih =>
    simp only [Positive,List.forall_mem_cons] at pl
    obtain ⟨w,t⟩ := ih pl.2 (a+n)
    rw [sumsFrom]
    refine ⟨List.pairwise_cons.mpr ⟨t,w⟩,?_⟩
    simp only [List.forall_mem_cons]
    exact ⟨by omega,fun x m => Nat.lt_trans (by omega) (t x m)⟩

theorem palette (pl : Positive c) : Palette (sums c) :=
  ⟨(sums_ok pl 0).1,(sums_ok pl 0).2⟩

theorem problem71 (hc : Positive c) (hb : Boundary b) (h : Bounded b s) :
    let C := sums c
    let T := transform C b
    (∀ k, k ≤ start C s ↔ k ≤ C.length ∧ ∀ i, i < k → val C i ∈ floors s) ∧
    Bounded b (T s) ∧ widths (T s) = widths s ∧ other C (T s) = other C s ∧
    T (T s) = s ∧ start C (T s) = returns C b s ∧ returns C b (T s) = start C s :=
  ⟨run_exact (palette hc).inc (data_of hb h).ok.inc,symmetry (palette hc) hb h⟩
end FL
