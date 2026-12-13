import CapBall101
import CapResidue101

/-!
# Residue slope labels imply the exact finite split used by the rank increment

The two labels for a mark determine its slope to a fixed additive precision.
Neither residue fields nor original valued fields carry an ordered field
structure. The final rank is taken only in the separate real witness field.
-/

namespace CapSlope101
open Lean.Grind CapVal101 CapResidue101 CapBall101 CapChart101 CapRoles101
noncomputable section
variable {F V I : Type} [Field F] {v : Place F} {t : Int} {x y l : V → F}
  {s : List V} {L : List I} {q : I → Four V} {P : F → Prop} {d : V → Bool}
  {a b c e : V} {u w M : F}

def signed (d : Bool) (x : F) := if d then x else -x

def Oriented (P : F → Prop) (d : V → Bool) (x : V → F) (a b : V) :=
  d a=d b ∧ P (signed (d a) (x b-x a))

def SignData (P : F → Prop) (d : V → Bool) (x : V → F) (p : Four V) :=
  Oriented P d x p.a p.b ∧ Oriented P d x p.c p.d

def same (v : Place F) (t : Int) (l : V → F) (a b : V) := At v (l a-l b) t

structure Model (v : Place F) (s : List V) (L : List I) (q : I → Four V)
    (x y l : V → F) (t : Int) : Prop where
  varied : ∃ z ∈ s, ¬At v (l z) t
  base : ∃ i ∈ L, At v (l (q i).a) t ∧ At v (l (q i).c) t
  entry : ∀ i ∈ L, same v t l (q i).a (q i).b ∧ same v t l (q i).c (q i).d ∧
    ∃ M : F, At v (M-(l (q i).a+l (q i).c)) t ∧
      y (q i).b - y (q i).a=M*(x (q i).b - x (q i).a) ∧
      y (q i).d - y (q i).c=M*(x (q i).d - x (q i).c)

theorem refl (v : Place F) (t : Int) (l : V → F) (a : V) : same v t l a a :=
  .inl (by grind)

theorem sym (h : same v t l a b) : same v t l b a := by
  unfold same at *
  rw [show l b-l a= -(l a-l b) by grind]
  exact h.neg

theorem pair (h : same v t l a b) (h' : same v t l b c) : same v t l a c := by
  unfold same at *
  rw [show l a-l c=(l a-l b)+(l b-l c) by grind]
  exact h.add h'

theorem separated (hd : (same v t l a b ∧ ¬same v t l c e) ∨
    (¬same v t l a b ∧ same v t l c e)) : ¬At v (l a+l c-(l b+l e)) t := by
  intro h
  unfold same at hd
  rcases hd with ⟨he,hn⟩|⟨hn,he⟩
  · have hh := h.sub he
    rw [show l a+l c-(l b+l e)-(l a-l b)=l c-l e by grind] at hh
    exact hn hh
  · have hh := h.sub he
    rw [show l a+l c-(l b+l e)-(l c-l e)=l a-l b by grind] at hh
    exact hn hh

theorem slope_near (h : At v (M-(l a+l c)) t) (h₁ : same v t l a b)
    (h₂ : same v t l c e) : At v (M-(l b+l e)) t := by
  unfold same at h₁ h₂
  rw [show M-(l b+l e)=(M-(l a+l c))+(l a-l b)+(l c-l e) by grind]
  exact (h.add h₁).add h₂

def factor (u w M : F) := (M+M-(u+w))/(u-w)

def probe (x y : V → F) (u w : F) (a : V) := (y a+y a-(u+w)*x a)/(u-w)

theorem separator_pos (hu : ¬At v (u-w) t) : u-w ≠ 0 :=
  fun he => hu (.inl he)

theorem factor_near (hu : ¬At v (u-w) t) (hm : At v (M-u) t) :
    NearPositive v (factor u w M) := by
  have hx : Precise v (u-w) (v.ord (u-w)) := ⟨separator_pos hu,rfl⟩
  have ht : v.ord (u-w) < t := by
    by_cases h : t ≤ v.ord (u-w)
    · exact False.elim (hu (.inr h))
    · omega
  have he : factor u w M*(u-w)=M+M-(u+w) := Field.div_mul_cancel hx.nz
  have hh := hm.add hm
  rw [show M-u+(M-u)=(factor u w M-1)*(u-w) by grind] at hh
  exact near_one ((cancel_at hh hx).lower (by omega))

theorem probe_change (hu : ¬At v (u-w) t) (he : y b-y a=M*(x b-x a)) :
    probe x y u w b-probe x y u w a=factor u w M*(x b-x a) := by
  have hn := separator_pos hu
  have h₁ : probe x y u w a*(u-w)=y a+y a-(u+w)*x a := Field.div_mul_cancel hn
  have h₂ : probe x y u w b*(u-w)=y b+y b-(u+w)*x b := Field.div_mul_cancel hn
  have h₃ : factor u w M*(u-w)=M+M-(u+w) := Field.div_mul_cancel hn
  have h₄ : ((probe x y u w b-probe x y u w a)-factor u w M*(x b-x a))*(u-w)=0 := by
    grind
  grind

theorem probe_flip (hu : ¬At v (u-w) t) (x y : V → F) (a : V) :
    probe x y w u a= -probe x y u w a := by
  have hn := separator_pos hu
  have h₁ : probe x y u w a*(u-w)=y a+y a-(u+w)*x a := Field.div_mul_cancel hn
  have h₂ : probe x y w u a*(w-u)=y a+y a-(w+u)*x a := Field.div_mul_cancel (by grind)
  have h₃ : (probe x y w u a+probe x y u w a)*(u-w)=0 := by grind
  grind

def sample (x y : V → F) (u w : F) (d : V → Bool) (a : V) :=
  signed (d a) (probe x y u w a)

theorem sign_step (hp : Cone v P) (hn : Oriented P d x a b)
    (hu : ¬At v (u-w) t) (hm : At v (M-u) t) (he : y b-y a=M*(x b-x a)) :
    P (sample x y u w d b-sample x y u w d a) := by
  obtain ⟨hd,h₁⟩ := hn
  have h₂ := hp.scale (factor_near hu hm) h₁
  have h₃ := probe_change hu he
  unfold sample
  rw [← hd]
  unfold signed at *
  split <;> grind

theorem sample_neg (hu : ¬At v (u-w) t) (x y : V → F) (d : V → Bool) (a : V) :
    sample x y w u d a= -sample x y u w d a := by
  unfold sample signed
  rw [probe_flip hu]
  split <;> grind

theorem sign_back (hp : Cone v P) (hn : Oriented P d x a b)
    (hu : ¬At v (u-w) t) (hm : At v (M-w) t) (he : y b-y a=M*(x b-x a)) :
    P (sample x y u w d a-sample x y u w d b) := by
  have hneg : ¬At v (w-u) t := by
    intro h
    have hh := h.neg
    rw [show -(w-u)=u-w by grind] at hh
    exact hu hh
  have hh := sign_step hp hn hneg hm he
  rw [sample_neg hu,sample_neg hu,show -sample x y u w d b - -sample x y u w d a=
    sample x y u w d a-sample x y u w d b by grind] at hh
  exact hh

theorem Model.changed (hm : Model v s L q x y l t)
    {role : V → Role} (hi : ∀ i ∈ L, (q i).InList s) (hr : ∀ i ∈ L, (q i).Aligned role) :
    ∃ p ∈ s, ∃ z ∈ s, role p=role z ∧ ¬same v t l p z := by
  obtain ⟨p,hp,hn⟩ := hm.varied
  obtain ⟨i,he,ha,hc⟩ := hm.base
  obtain ⟨hab,hcd,_⟩ := hm.entry i he
  obtain ⟨hA,hB,hC,hD⟩ := hr i he
  obtain ⟨hmA,hmB,hmC,hmD⟩ := hi i he
  have away {b : V} (hb : At v (l b) t) : ¬ same v t l p b := by
    intro hh
    unfold same at hh
    have ht := hh.add hb
    rw [show l p-l b+l b=l p by grind] at ht
    exact hn ht
  refine ⟨p,hp,?_⟩
  cases h : role p with
  | A => exact ⟨_,hmA,hA.symm,away ha⟩
  | B => exact ⟨_,hmB,hB.symm,fun hh => away ha (pair hh (sym hab))⟩
  | C => exact ⟨_,hmC,hC.symm,away hc⟩
  | D => exact ⟨_,hmD,hD.symm,fun hh => away hc (pair hh (sym hcd))⟩

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem Model.opposite (hm : Model v s L q x y l t) (hp : Cone v P)
    (hi : ∀ i ∈ L, (q i).InList s) (hs : ∀ i ∈ L, SignData P d x (q i))
    {u w u' w' : V} (hd : (same v t l u u' ∧ ¬same v t l w w') ∨
      (¬same v t l u u' ∧ same v t l w w')) :
    Opposite R (Edges L q) (same v t l) u w u' w' := by
  have hsep := separated hd
  let f := sample x y (l u+l w) (l u'+l w') d
  refine ⟨rank R s P f,?_,?_⟩
  · intro a b c e h ha hc
    obtain ⟨i,he,hq⟩ := h
    obtain ⟨hA,_,hC,_⟩ := (show a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ e ∈ s by
      have := hi i he; rw [hq] at this; exact this)
    have hor := hs i he
    have hent := hm.entry i he
    rw [hq] at hor hent
    obtain ⟨_,_,M,hM,h₁,h₂⟩ := hent
    have hnear := slope_near hM ha hc
    exact ⟨hp.ascend hA (sign_step hp hor.1 hsep hnear h₁),
      hp.ascend hC (sign_step hp hor.2 hsep hnear h₂)⟩
  · intro a b c e h ha hc
    obtain ⟨i,he,hq⟩ := h
    obtain ⟨_,hB,_,hD⟩ := (show a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ e ∈ s by
      have := hi i he; rw [hq] at this; exact this)
    have hor := hs i he
    have hent := hm.entry i he
    rw [hq] at hor hent
    obtain ⟨_,_,M,hM,h₁,h₂⟩ := hent
    have hnear := slope_near hM ha hc
    have hba : rank R s P f b < rank R s P f a :=
      hp.ascend hB (sign_back hp hor.1 hsep hnear h₁)
    have hec : rank R s P f e < rank R s P f c :=
      hp.ascend hD (sign_back hp hor.2 hsep hnear h₂)
    grind

theorem Model.split (hm : Model v s L q x y l t) (hp : Cone v P)
    (hi : ∀ i ∈ L, (q i).InList s) (hs : ∀ i ∈ L, SignData P d x (q i))
    {role : V → Role} (hr : ∀ i ∈ L, (q i).Aligned role) :
    Split R s role (Edges L q) (same v t l) := by
  refine ⟨fun _ _ => refl _ _ _ _,fun _ _ _ _ h => sym h,
    fun _ _ _ _ _ _ h h' => pair h h',hm.changed hi hr,?_,?_⟩
  · intro a b c e h
    obtain ⟨i,he,hq⟩ := h
    have hh := hm.entry i he
    rw [hq] at hh
    exact ⟨hh.1,hh.2.1⟩
  · intro _ _ _ _ _ _ _ _ hd
    exact hm.opposite hp hi hs hd

end
end CapSlope101

#print axioms CapSlope101.factor_near
#print axioms CapSlope101.Model.opposite
#print axioms CapSlope101.Model.split

