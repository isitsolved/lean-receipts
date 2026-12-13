import CapSlope101

/-!
# Two-scale labels for a valued four-point configuration

Use one of the two affine charts (x,y) and (1/x,y/x). An integer half-step
between the two scales exactly resolves ties. No extension of valued fields,
residue map, choice of uniformizer, or generic-order hypothesis is used.
-/

namespace CapHalves101
open Lean.Grind CapVal101 CapResidue101 CapBall101 CapSlope101 CapRoles101
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {F V I : Type} [Field F] {v : Place F} {k t : Int} {x y : V → F}
  {s : List V} {L : List I} {q : I → Four V} {a b c e : V} {u w M B : F}


def Crosses (v : Place F) (k : Int) (x : V → F) (p : Four V) :=
  (At v (x p.a) k ∧ At v (x p.b) k ∧ ¬At v (x p.c) k ∧ ¬At v (x p.d) k) ∨
  (¬At v (x p.a) k ∧ ¬At v (x p.b) k ∧ At v (x p.c) k ∧ At v (x p.d) k)

def Line (x y : V → F) (p : Four V) :=
  ∃ M B : F, y p.a=M*x p.a+B ∧ y p.b=M*x p.b+B ∧
    y p.c=M*x p.c+B ∧ y p.d=M*x p.d+B

def invx (x : V → F) (a : V) := 1/x a

def res (x y : V → F) (a : V) := y a/x a

theorem inv_product {x : F} (hx : x ≠ 0) : 1/x*x=1 := Field.div_mul_cancel hx

theorem inv_nz (hx : x a ≠ 0) : invx x a ≠ 0 := by
  unfold invx
  have := inv_product hx
  grind

theorem res_nz (hx : x a ≠ 0) (hy : y a ≠ 0) : res x y a ≠ 0 := by
  unfold res
  have : y a/x a*x a=y a := Field.div_mul_cancel hx
  grind

theorem res_inv (hx : x a ≠ 0) : res (invx x) (res x y) a=y a := by
  have hn := inv_nz hx
  have he : res (invx x) (res x y) a * invx x a = res x y a := Field.div_mul_cancel hn
  have he' : res x y a*x a = y a := Field.div_mul_cancel hx
  have hm : invx x a*x a = 1 := inv_product hx
  grind

theorem at_inv (v : Place F) (k : Int) (hx : x a ≠ 0) :
    At v (invx x a) (1-k) ↔ ¬At v (x a) k := by
  have he := v.prod _ _ (inv_nz hx) hx
  rw [show invx x a*x a=1 from inv_product hx,v.one] at he
  unfold At
  have := inv_nz hx
  grind

theorem rotate_cross {p : Four V} (hc : Crosses v k x p) (hi : p.InList s)
    (hn : ∀ p ∈ s, x p≠0) :
    Crosses v (1-k) (invx x) p := by
  obtain ⟨ha,hb,hc',hd⟩ := hi
  unfold Crosses at *
  rw [at_inv v k (hn _ ha),at_inv v k (hn _ hb),at_inv v k (hn _ hc'),at_inv v k (hn _ hd)]
  grind

theorem rotate_line {p : Four V} (hl : Line x y p) (hi : p.InList s)
    (hn : ∀ z ∈ s, x z≠0) :
    Line (invx x) (res x y) p := by
  obtain ⟨M,B,ha,hb,hc,hd⟩ := hl
  obtain ⟨ia,ib,ic,id⟩ := hi
  have transfer {z : V} (hz : z ∈ s) (he : y z=M*x z+B) :
      res x y z=B*invx x z+M := by
    have nz := hn _ hz
    have hx : invx x z*x z=1 := inv_product nz
    have hy : res x y z*x z=y z := Field.div_mul_cancel nz
    grind
  exact ⟨B,M,transfer ia ha,transfer ib hb,transfer ic hc,transfer id hd⟩

structure Bounds (v : Place F) (k t : Int) (s : List V) (x y : V → F) : Prop where
  inside : ∀ p ∈ s, At v (x p) k → At v (y p) (t+k)
  outside : ∀ p ∈ s, ¬At v (x p) k → At v (res x y p) t
  attained : ∃ p ∈ s, ¬At v (x p) k ∧ ¬At v (res x y p) (t+1)

def lab (v : Place F) (k : Int) (x y : V → F) (p : V) :=
  if At v (x p) k then 0 else res x y p

theorem lab_zero (v : Place F) (k : Int) (hx : x a ≠ 0) (h : y a=0) :
    lab v k x y a=0 := by
  have he : res x y a*x a=y a := Field.div_mul_cancel hx
  unfold lab
  split <;> grind

theorem exact_outer (h : ¬At v u k) :
    Precise v u (v.ord u) ∧ v.ord u<k := by
  unfold At at h
  exact ⟨⟨by grind,rfl⟩,by omega⟩

theorem Bounds.control (h : Bounds v k t s x y) (ha : a∈s) (hc : c∈s)
    (hi : At v (x a) k) (ho : ¬At v (x c) k)
    (he : y a=M*x a+B) (hf : y c=M*x c+B) : At v B (t+k) := by
  obtain ⟨hn,hk⟩ := exact_outer ho
  have hd := hn.subtract (hi.lower (by omega))
  have hy := h.inside _ ha hi
  have hz := (h.outside _ hc ho).mul hn.atLeast
  rw [show res x y c*x c=y c from Field.div_mul_cancel hn.nz] at hz
  have hm := hz.sub (hy.lower (by omega))
  rw [show y c-y a=M*(x c-x a) by grind] at hm
  have ht := cancel_at hm hd
  rw [show t+v.ord (x c)-v.ord (x c)=t by omega] at ht
  have hb := hy.sub (ht.mul hi)
  rw [show y a-M*x a=B by grind] at hb
  exact hb

theorem lab_close (ho : ¬At v (x c) k) (he : y c=M*x c+B) (hb : At v B (t+k)) :
    At v (lab v k x y c-M) (t+1) := by
  obtain ⟨hn,hk⟩ := exact_outer ho
  have hy : res x y c*x c=y c := Field.div_mul_cancel hn.nz
  rw [show B=(res x y c-M)*x c by grind] at hb
  have hl := cancel_at hb hn
  unfold lab
  rw [if_neg ho]
  exact hl.lower (by omega)

theorem Bounds.left (h : Bounds v k t s x y) (ha : a∈s) (hc : c∈s)
    (hi : At v (x a) k) (hi' : At v (x b) k)
    (ho : ¬At v (x c) k) (ho' : ¬At v (x e) k)
    (he : y a=M*x a+B) (hf : y c=M*x c+B) (hg : y e=M*x e+B) :
    same v (t+1) (lab v k x y) a b ∧ same v (t+1) (lab v k x y) c e ∧
      At v (M-(lab v k x y a+lab v k x y c)) (t+1) := by
  have hb := h.control ha hc hi ho he hf
  have h₁ := lab_close ho hf hb
  have h₂ := lab_close ho' hg hb
  have z : lab v k x y a=0 := if_pos hi
  refine ⟨?_,?_,?_⟩
  · unfold same
    rw [z,show lab v k x y b=0 from if_pos hi']
    exact .inl (by grind)
  · unfold same
    have hh := h₁.sub h₂
    rw [show lab v k x y c-M-(lab v k x y e-M)=lab v k x y c-lab v k x y e by grind] at hh
    exact hh
  · rw [z,show M-(0+lab v k x y c)= -(lab v k x y c-M) by grind]
    exact h₁.neg

def Anchor (L : List I) (q : I → Four V) (y : V → F) :=
  ∃ i ∈ L, y (q i).a=0 ∧ y (q i).c=0

theorem Bounds.toModel (h : Bounds v k t s x y) (hn : ∀ p ∈ s, x p≠0)
    (hi : ∀ i ∈ L, (q i).InList s) (hc : ∀ i ∈ L, Crosses v k x (q i))
    (hl : ∀ i ∈ L, Line x y (q i)) (ha : Anchor L q y) :
    Model v s L q x y (lab v k x y) (t+1) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨p,hp,ho,he⟩ := h.attained
    exact ⟨p,hp,by unfold lab; rw [if_neg ho]; exact he⟩
  · obtain ⟨i,he,ha,hc⟩ := ha
    obtain ⟨A,_,C,_⟩ := hi i he
    exact ⟨i,he,.inl (lab_zero v k (hn _ A) ha),.inl (lab_zero v k (hn _ C) hc)⟩
  · intro i hh
    obtain ⟨A,_,C,_⟩ := hi i hh
    obtain ⟨M,B,ha,hb,hc',hd⟩ := hl i hh
    rcases hc i hh with ⟨u,v',w,e⟩|⟨u,v',w,e⟩
    · obtain ⟨h₁,h₂,h₃⟩ := h.left A C u v' w e ha hc' hd
      exact ⟨h₁,h₂,M,h₃,by grind,by grind⟩
    · obtain ⟨h₁,h₂,h₃⟩ := h.left C A w e u v' hc' ha hb
      refine ⟨h₂,h₁,M,?_,by grind,by grind⟩
      rw [show lab v k x y (q i).a+lab v k x y (q i).c=
        lab v k x y (q i).c+lab v k x y (q i).a by grind]
      exact h₃

/-- Parity distinguishes the two possible winning sides. -/
def score (v : Place F) (k : Int) (x y : V → F) (p : V) :=
  if At v (x p) k then 2*v.ord (y p) else 2*v.ord (res x y p)+2*k-1

theorem minimize (s : List V) (f : V → Int) (T : V → Prop)
    (ht : ∃ p ∈ s, T p) : ∃ p ∈ s, T p ∧ ∀ z ∈ s, T z → f p ≤ f z := by
  induction s with
  | nil => simp at ht
  | cons p s ih =>
    by_cases h : ∃ z ∈ s, T z
    · obtain ⟨z,hz,htz,hm⟩ := ih h
      by_cases hp : T p ∧ f p≤f z
      · exact ⟨p,by simp,hp.1,by intro a ha; simp at ha; grind⟩
      · exact ⟨z,by simp [hz],htz,by intro a ha; simp at ha; grind⟩
    · have hp : T p := by simp at ht; grind
      exact ⟨p,by simp,hp,by intro a ha; simp at ha; grind⟩

theorem balance (v : Place F) (k : Int) (hn : ∀ p ∈ s, x p≠0)
    (hy : ∃ p ∈ s, y p≠0) :
    (∃ t, Bounds v k t s x y) ∨ (∃ t, Bounds v (1-k) t s (invx x) (res x y)) := by
  obtain ⟨p,hp,hy,hm⟩ := minimize s (score v k x y) (fun z => y z≠0) hy
  by_cases h : At v (x p) k
  · right
    unfold score at hm
    rw [if_pos h] at hm
    refine ⟨v.ord (y p),?_,?_,p,hp,?_,?_⟩
    · intro z hz h'
      have ho := (at_inv v k (hn _ hz)).mp h'
      by_cases hn' : y z=0
      · have he : res x y z*x z=y z := Field.div_mul_cancel (hn _ hz)
        exact .inl (by have := hn _ hz; grind)
      have hh := hm z hz hn'
      rw [if_neg ho] at hh
      exact .inr (by omega)
    · intro z hz h'
      have hi : At v (x z) k := by have := at_inv v k (hn _ hz); grind
      rw [res_inv (hn _ hz)]
      by_cases hn' : y z=0
      · exact .inl hn'
      have hh := hm z hz hn'
      rw [if_pos hi] at hh
      exact .inr (by omega)
    · exact fun ht => (at_inv v k (hn _ hp)).mp ht h
    · rw [res_inv (hn _ hp)]
      exact (show Precise v (y p) (v.ord (y p)) from ⟨hy,rfl⟩).notMore
  · left
    unfold score at hm
    rw [if_neg h] at hm
    refine ⟨v.ord (res x y p),?_,?_,p,hp,h,?_⟩
    · intro z hz h'
      by_cases hn' : y z=0
      · exact .inl hn'
      have hh := hm z hz hn'
      rw [if_pos h'] at hh
      exact .inr (by omega)
    · intro z hz h'
      by_cases hn' : y z=0
      · have he : res x y z*x z=y z := Field.div_mul_cancel (hn _ hz)
        exact .inl (by have := hn _ hz; grind)
      have hh := hm z hz hn'
      rw [if_neg h'] at hh
      exact .inr (by omega)
    · exact (show Precise v (res x y p) (v.ord (res x y p)) from
        ⟨res_nz (hn _ hp) hy,rfl⟩).notMore

theorem labels (hn : ∀ p ∈ s, x p≠0)
    (hi : ∀ i ∈ L, (q i).InList s) (hc : ∀ i ∈ L, Crosses v k x (q i))
    (hl : ∀ i ∈ L, Line x y (q i)) (ha : Anchor L q y) (hy : ∃ p ∈ s, y p≠0) :
    (∃ l t, Model v s L q x y l t) ∨ (∃ l t, Model v s L q (invx x) (res x y) l t) := by
  rcases balance v k hn hy with ⟨t,ht⟩|⟨t,ht⟩
  · exact .inl ⟨_,_,ht.toModel hn hi hc hl ha⟩
  · right
    refine ⟨_,_,ht.toModel (fun _ h => inv_nz (hn _ h)) hi
      (fun i h => rotate_cross (hc i h) (hi i h) hn)
      (fun i h => rotate_line (hl i h) (hi i h) hn) ?_⟩
    obtain ⟨i,he,ha,hc⟩ := ha
    obtain ⟨A,_,C,_⟩ := hi i he
    have hz {z : V} (h : z∈s) (he : y z=0) : res x y z=0 := by
      have := hn z h
      have : res x y z*x z=y z := Field.div_mul_cancel this
      grind
    exact ⟨i,he,hz A ha,hz C hc⟩

end
end CapHalves101

#print axioms CapHalves101.balance
#print axioms CapHalves101.Bounds.toModel
#print axioms CapHalves101.labels

