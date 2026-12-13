import CapTriple101
import CapReduction101

/-!
# Reduction of a normalized 3+1 chart to affine slope data

Only the finite place axioms enter the normalization. The vertical scale
is taken from the actual nonzero entries on the finite restriction. Hence
every active restriction has a genuine nonconstant incidence split.
-/

namespace CapAffineSplit101
open Lean.Grind CapVal101 CapResidue101 CapBall101 CapHalves101
  CapProject101 CapTriple101 CapReduction101
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {F V I : Type} [Field F] {v : Place F} {s : List V}
  {x y : V → F} {a b c d : V} {L : List I} {q : I → Four V}
  {p : Four V} {u w : F}

def ordinate (v : Place F) (x y : V → F) (a : V) :=
  if At v (x a) 0 then y a else y a/x a

def divided (y : V → F) (u : F) (a : V) := y a/u


theorem out_nz (h : ¬At v u 0) : u≠0 := fun e => h (.inl e)

theorem ordinate_div (v : Place F) (x y : V → F) (a : V) (hu : u≠0) :
    ordinate v x (divided y u) a=ordinate v x y a/u := by
  unfold ordinate divided
  split
  · rfl
  · rename_i h
    have hn := out_nz h
    have h₁ : y a/u/x a*x a=y a/u := Field.div_mul_cancel hn
    have h₂ : y a/x a/u*u=y a/x a := Field.div_mul_cancel hu
    have h₃ : y a/u*u=y a := Field.div_mul_cancel hu
    have h₄ : y a/x a*x a=y a := Field.div_mul_cancel hn
    grind

theorem ordinate_nz (v : Place F) (x : V → F) (h : y a≠0) :
    ordinate v x y a≠0 := by
  unfold ordinate
  split
  · exact h
  · rename_i h'
    exact res_nz (out_nz h') h

theorem normalize (v : Place F) (x : V → F) (hy : ∃ a ∈ s, y a≠0) :
    ∃ u : F, u≠0 ∧
      (∀ a ∈ s, At v (ordinate v x (divided y u) a) 0) ∧
      ∃ a ∈ s, red v (ordinate v x (divided y u) a) ≠ 0 := by
  let b := ordinate v x y
  have h : ∃ a ∈ s, b a ≠ 0 := by
    obtain ⟨a,ha,hn⟩ := hy
    exact ⟨a,ha,ordinate_nz v x hn⟩
  obtain ⟨z,hz,hn,hm⟩ := minimize s (fun i => v.ord (b i)) (fun i => b i≠0) h
  have hp : Precise v (b z) (v.ord (b z)) := ⟨hn,rfl⟩
  refine ⟨b z,hn,?_,z,hz,?_⟩
  · intro a ha
    rw [ordinate_div _ _ _ _ hn]
    have hl : At v (b a) (v.ord (b z)) := by
      by_cases h : b a=0
      · exact .inl h
      · exact .inr (hm a ha h)
    have ht := div_at hl hp
    rw [Int.sub_self] at ht
    exact ht
  · rw [ordinate_div _ _ _ _ hn]
    have ht := hp.div hp
    rw [Int.sub_self] at ht
    exact red_nz ht

theorem anchor_div (ha : Anchor L q y) (hu : u≠0) : Anchor L q (divided y u) := by
  obtain ⟨i,hi,h₁,h₂⟩ := ha
  have hz {a : V} (h : y a=0) : divided y u a=0 := by
    have he : divided y u a*u=y a := Field.div_mul_cancel hu
    grind
  exact ⟨i,hi,hz h₁,hz h₂⟩

theorem line_div (hl : Line x y p) (hu : u≠0) (hw : w≠0) :
    Line (divided x u) (divided y w) p := by
  obtain ⟨M,B,ha,hb,hc,hd⟩ := hl
  have h₁ : M*u/w*w=M*u := Field.div_mul_cancel hw
  have h₂ : B/w*w=B := Field.div_mul_cancel hw
  have he {a : V} (h : y a=M*x a+B) :
      divided y w a=M*u/w*divided x u a+B/w := by
    have hx : divided x u a*u=x a := Field.div_mul_cancel hu
    have hy : divided y w a*w=y a := Field.div_mul_cancel hw
    grind
  exact ⟨M*u/w,B/w,he ha,he hb,he hc,he hd⟩

structure TripleAt (v : Place F) (x : V → F) (p : Four V) : Prop where
  first : At v (x p.a) 0
  second : At v (x p.b) 0
  third : At v (x p.c) 0
  out : ¬At v (x p.d) 0
  diff : Precise v (x p.a-x p.b) 0

def reduced (v : Place F) (x : V → F) (a : V) := red v (x a)

def Incides (x y : V → F) (p : Four V) :=
  ∃ B : F, y p.a=y p.d*x p.a+B ∧ y p.b=y p.d*x p.b+B ∧ y p.c=y p.d*x p.c+B

structure Split (s : List V) (L : List I) (q : I → Four V) (x y : V → F) : Prop where
  base : ∃ i ∈ L, y (q i).a=0 ∧ y (q i).b=0 ∧ y (q i).c=0 ∧ y (q i).d=0
  varied : ∃ a ∈ s, y a≠0
  incident : ∀ i ∈ L, Incides x y (q i)

theorem ordinate_inner (hi : At v (x a) 0) (y : V → F) :
    ordinate v x y a=y a := if_pos hi

theorem slope_bounds (ht : TripleAt v x p) {M B : F}
    (ha : y p.a=M*x p.a+B) (hb : y p.b=M*x p.b+B)
    (hy : At v (ordinate v x y p.a) 0) (hy' : At v (ordinate v x y p.b) 0) :
    At v M 0 ∧ At v B 0 := by
  rw [ordinate_inner ht.first] at hy
  rw [ordinate_inner ht.second] at hy'
  have hh := hy.sub hy'
  rw [show y p.a-y p.b=M*(x p.a-x p.b) by grind] at hh
  have hm : At v M 0 := cancel_at hh ht.diff
  have h' := hy.sub (hm.mul ht.first)
  rw [show y p.a-M*x p.a=B by grind] at h'
  exact ⟨hm,h'⟩

theorem slope_out {M B : F} (ho : ¬At v (x d) 0)
    (hd : y d=M*x d+B) (hm : At v M 0) (hb : At v B 0) :
    red v (ordinate v x y d)=red v M := by
  obtain ⟨hn,hk⟩ := exact_outer ho
  have he : y d/x d*x d=y d := Field.div_mul_cancel hn.nz
  rw [show B=(y d/x d-M)*x d by grind] at hb
  have hh : At v (y d/x d-M) 1 := (cancel_at hb hn).lower (by omega)
  have hl := (hh.lower (by decide : (0:Int)≤1)).add hm
  rw [show y d/x d-M+M=y d/x d by grind] at hl
  rw [ordinate,if_neg ho,red_iff hl hm]
  exact hh

theorem reduce_line (ht : TripleAt v x p) (hl : Line x y p)
    (hy : At v (ordinate v x y p.a) 0) (hy' : At v (ordinate v x y p.b) 0) :
    Incides (reduced v x) (reduced v (ordinate v x y)) p := by
  obtain ⟨M,B,ha,hb,hc,hd⟩ := hl
  obtain ⟨hm,hB⟩ := slope_bounds ht ha hb hy hy'
  have h' := slope_out ht.out hd hm hB
  have good {a : V} (hi : At v (x a) 0) (he : y a=M*x a+B) :
      red v (ordinate v x y a)=red v (ordinate v x y p.d)*red v (x a)+red v B := by
    rw [ordinate_inner hi,he,h',red_add (hm.mul hi) hB,red_mul hm hi]
  exact ⟨red v B,good ht.first ha,good ht.second hb,good ht.third hc⟩

theorem reduce_anchor (ht : TripleAt v x p) (hs : Precise v (x p.a-x p.c) 0)
    (hl : Incides (reduced v x) (reduced v (ordinate v x y)) p)
    (ha : y p.a=0) (hc : y p.c=0) :
    red v (ordinate v x y p.a)=0 ∧ red v (ordinate v x y p.b)=0 ∧
    red v (ordinate v x y p.c)=0 ∧ red v (ordinate v x y p.d)=0 := by
  obtain ⟨B,h₁,h₂,h₃⟩ := hl
  have hne : red v (x p.a)≠red v (x p.c) :=
    fun he => hs.notMore ((red_iff ht.first ht.third).mp he)
  have hz : red v (ordinate v x y p.a)=0 := by rw [ordinate_inner ht.first,ha,red_zero]
  have hz' : red v (ordinate v x y p.c)=0 := by rw [ordinate_inner ht.third,hc,red_zero]
  unfold reduced at *
  grind

theorem reduce_split (hu : u≠0) (hm : ∀ i∈L, (q i).InList s)
    (ht : ∀ i∈L, TripleAt v (divided x u) (q i) ∧
      Precise v (divided x u (q i).a-divided x u (q i).c) 0)
    (ha : Anchor L q y) (hy : ∃ i ∈ s, y i≠0) (hl : ∀ i∈L, Line x y (q i)) :
    ∃ Y : V → K v, Split s L q (reduced v (divided x u)) Y := by
  obtain ⟨w,hw,hbound,hvar⟩ := normalize v (divided x u) hy
  let Y := reduced v (ordinate v (divided x u) (divided y w))
  have he (i : I) (hi : i∈L) : Incides (reduced v (divided x u)) Y (q i) :=
    reduce_line (ht i hi).1 (line_div (hl i hi) hu hw)
      (hbound _ (hm i hi).1) (hbound _ (hm i hi).2.1)
  refine ⟨Y,?_,hvar,he⟩
  obtain ⟨i,hi,h₁,h₂⟩ := anchor_div ha hw
  exact ⟨i,hi,reduce_anchor (ht i hi).1 (ht i hi).2 (he i hi) h₁ h₂⟩

end
end CapAffineSplit101

#print axioms CapAffineSplit101.normalize
#print axioms CapAffineSplit101.reduce_split

