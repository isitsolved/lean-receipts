import CapAffineProject101

/-!
# A single common angular sector on the whole A × B rectangle

It is not enough to put the retained edges in a sector: the later line
blocks use *all* pairs of incident labels.  Two quadratic row pivots
produce actual global coordinate thresholds.  The ordering therefore
persists both on all pairs in every block and on every restriction.
-/

namespace CapSector101
open Lean.Grind CapBall101 CapAffineProject101 CapAD101
noncomputable section
open Classical
set_option maxHeartbeats 1600000
variable {F V I R : Type} [Field F] [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {s : List V} {L : List I}
  {q : I → Four V} {x y : V → F} {role : V → CapChart101.Role}

structure Plane (F R : Type) [Field F] [Field R] where
  re : F → R
  im : F → R
  re_sub : ∀ x y, re (x-y)=re x-re y
  im_sub : ∀ x y, im (x-y)=im x-im y
  re_mul : ∀ x y, re (x*y)=re x*re y-im x*im y
  im_mul : ∀ x y, im (x*y)=im x*re y+re x*im y
  inj : ∀ {x y}, re x=re y → im x=im y → x=y

def Narrow (u v : R) := 3*v<u ∧ -(3*v)<u

def axes (R : Type) [Field R] : List (R × R) :=
  [(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1),
   (1,2),(1,-2),(-1,2),(-1,-2),(2,1),(2,-1),(-2,1),(-2,-1)]


theorem quadrant (u w : R) (hu : 0 ≤ u) (hw : 0 ≤ w) (hne : u≠0 ∨ w≠0) :
    Narrow u w ∨ Narrow w (-u) ∨ Narrow (u+w) (w-u) ∨
      Narrow (2*u+w) (2*w-u) ∨ Narrow (u+2*w) (w-2*u) := by
  unfold Narrow
  grind

theorem covers (u w : R) (hne : u≠0 ∨ w≠0) :
    ∃ t ∈ axes R, Narrow (t.1*u+t.2*w) (t.1*w-t.2*u) := by
  by_cases hu : 0≤u
  · by_cases hw : 0≤w
    · rcases quadrant (u) (w) (by grind) (by grind) (by grind) with h|h|h|h|h
      · exact ⟨(1,0),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(0,1),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(1,1),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(2,1),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(1,2),by simp [axes],by unfold Narrow at *;simp only;grind⟩
    · rcases quadrant (-w) (u) (by grind) (by grind) (by grind) with h|h|h|h|h
      · exact ⟨(0,-1),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(1,0),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(1,-1),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(1,-2),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(2,-1),by simp [axes],by unfold Narrow at *;simp only;grind⟩
  · by_cases hw : 0≤w
    · rcases quadrant (w) (-u) (by grind) (by grind) (by grind) with h|h|h|h|h
      · exact ⟨(0,1),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(-1,0),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(-1,1),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(-1,2),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(-2,1),by simp [axes],by unfold Narrow at *;simp only;grind⟩
    · rcases quadrant (-u) (-w) (by grind) (by grind) (by grind) with h|h|h|h|h
      · exact ⟨(-1,0),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(0,-1),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(-1,-1),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(-2,-1),by simp [axes],by unfold Narrow at *;simp only;grind⟩
      · exact ⟨(-1,-2),by simp [axes],by unfold Narrow at *;simp only;grind⟩

def U (e : Plane F R) (d : R × R) (a : F) := d.1*e.re a+d.2*e.im a

def W (e : Plane F R) (d : R × R) (a : F) := d.1*e.im a-d.2*e.re a

def sector (e : Plane F R) (d : R × R) (a b : F) :=
  Narrow (U e d b-U e d a) (W e d b-W e d a)

theorem sector_exists (e : Plane F R) {a b : F} (hne : a≠b) :
    ∃ t∈axes R, sector e t a b := by
  have hd : e.re b-e.re a≠0 ∨ e.im b-e.im a≠0 := by
    apply Classical.byContradiction
    intro h
    exact hne (e.inj (by grind) (by grind))
  obtain ⟨t,ht,hn⟩ := covers _ _ hd
  refine ⟨t,ht,?_⟩
  unfold sector U W
  unfold Narrow at *
  grind

theorem select_axis (e : Plane F R) (pat : Pattern s L q role x) :
    ∃ d : R × R, ∃ r : List I, r.Sublist L ∧ L.length≤16*r.length ∧
      ∀ i ∈ r, sector e d (x (q i).a) (x (q i).b) := by
  let ok := fun d i => sector e d (x (q i).a) (x (q i).b)
  have ht (i : I) (hi : i∈L) : 1≤mass (axes R) (fun d => tick (ok d i)) := by
    have hn : x (q i).a ≠ x (q i).b := by
      intro he
      have ha := pat.apart _ _ ⟨i,hi,.inl rfl⟩ ⟨i,hi,.inr (.inl rfl)⟩ he
      obtain ⟨h₁,h₂,_⟩ := pat.aligned i hi
      grind
    obtain ⟨d,hd,hd'⟩ := sector_exists e hn
    exact Nat.le_trans (by rw [tick_true (show ok d i from hd')];omega)
      (mass_elem hd (fun d => tick (ok d i)))
  obtain ⟨d,_,hd⟩ := maximize (axes R) (by simp [axes]) (fun d => pop L (ok d))
  have h := mass_mono (f:=fun _ => 1) ht
  rw [mass_const,Nat.mul_one,mass_comm] at h
  have hh := mass_mono (g:=fun _ => pop L (ok d)) hd
  rw [mass_const] at hh
  refine ⟨d,_,CapBinary101.sub_choose L (ok d),?_,fun _ h => ((CapBinary101.mem_choose _ _).mp h).2⟩
  rw [select_length]
  exact Nat.le_trans h hh

omit [Field F] in
theorem gap_cut (hs : s.Nodup) (hn : 0<s.length)
    (hf : Family s L q) (f : V → R)
    (h : ∀ i ∈ L, f (q i).a<f (q i).b) :
    ∃ r : List I, r.Sublist L ∧ L.length*L.length ≤ 2*s.length*s.length*r.length ∧
      ∀ i ∈ r, ∀ j ∈ r, f (q i).a<f (q j).b := by
  let p := fun i z => f (q i).a < f z ∧ f z ≤ f (q i).b
  have hl := CapRank101.linear_of_pair_unique hf.unique hf.ids hf.member hf.distinct
  obtain ⟨z,_,r,hr,h₁,he⟩ := rank_pivot (fun i => (q i).a) (fun i => (q i).b)
    p hs hn hf.ids (fun i hi => (hf.member i hi).1) (fun i hi => (hf.member i hi).2.1)
    (fun i hi j hj ha hb => hl.ab i hi j hj (Prod.ext ha hb))
    (by
      intro i hi j hj h'
      have := h i hi
      have := h j hj
      unfold p
      grind)
  exact ⟨r,hr,h₁,fun i hi j hj => by
    have := (he i hi).1;have := (he j hj).2;grind⟩

def Rect (e : Plane F R) (d : R × R) (L : List I) (q : I → Four V) (x : V → F) :=
  ∀ i ∈ L, ∀ j ∈ L, sector e d (x (q i).a) (x (q j).b)

theorem hereditary {r : List I} (pat : Pattern s L q role x) (hr : r.Sublist L) :
    Pattern s r q role x := by
  refine ⟨pat.family.sub hr,fun i h => pat.aligned _ (hr.subset h),?_,?_⟩
  · intro a b ha hb
    obtain ⟨i,hi,h₁⟩ := ha
    obtain ⟨j,hj,h₂⟩ := hb
    exact pat.apart _ _ ⟨i,hr.subset hi,h₁⟩ ⟨j,hr.subset hj,h₂⟩
  · intro t ht l hl
    exact pat.split t ht l (fun _ h => hr.subset (hl h))

theorem rectangle (e : Plane F R) (pat : Pattern s L q role x)
    (hs : s.Nodup) (hn : 0<s.length) :
    ∃ d : R × R, ∃ r : List I, r.Sublist L ∧
      L.length^4≤(16^4*8)*s.length^6*r.length ∧ Pattern s r q role x ∧ Rect e d r q x := by
  obtain ⟨d,t,ht,hsz,h₁⟩ := select_axis e pat
  let f := fun a => U e d (x a)-3*W e d (x a)
  let g := fun a => U e d (x a)+3*W e d (x a)
  have h₂ (i : I) (hi : i ∈ t) : f (q i).a<f (q i).b ∧ g (q i).a<g (q i).b := by
    have := h₁ i hi
    unfold sector Narrow at this
    unfold f g
    grind
  obtain ⟨w,hw,h₃,hf⟩ := gap_cut hs hn (pat.family.sub ht) f (fun i h => (h₂ i h).1)
  obtain ⟨r,hr,h₄,hg⟩ := gap_cut hs hn (pat.family.sub (hw.trans ht)) g
    (fun i h => (h₂ i (hw.subset h)).2)
  have hs' := hr.trans (hw.trans ht)
  refine ⟨d,r,hs',?_,hereditary pat hs',?_⟩
  · apply Nat.le_trans (Nat.pow_le_pow_left hsz _)
    rw [Nat.mul_pow]
    have h₅ := Nat.mul_le_mul h₃ h₃
    have h₆ := Nat.mul_le_mul_left (4*s.length^4) h₄
    grind
  · intro i hi j hj
    have h₅ := hf i (hr.subset hi) j (hr.subset hj)
    have h₆ := hg i hi j hj
    unfold f at h₅
    unfold g at h₆
    unfold sector Narrow
    grind

end
end CapSector101

#print axioms CapSector101.rectangle

