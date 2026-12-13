import CapAuxFG101
import CapSeedLine101
/-!
# One common function field for the entire auxiliary trajectory

This is a reduction, not a proof of the two remaining inputs NoDenseAdd
and BoundedWindows. In particular the latter is uniform only for each
**fixed** finite extension of the complex rational function field.
-/
namespace CapAuxWindow101
open Classical Filter CapAuxiliary101.Lifted CapChosen101 CapRef101 CapBits101
  CapScaleVal101 CapLineTest101 CapChart101 CapProtect101 CapVal101 CapQuad101
  CapDiagonal101 CapWide101 CapCluster101
open CapAD101 (Quad)
open CapBall101 (Four Reorder)
noncomputable section
set_option maxHeartbeats 1700000
variable {V:Type} {ν:Code} {L M:Ref→Prop} {d q k D:ℕ}
  {a b p:Ref} {K:IntermediateField RF AC}

structure Window (K:IntermediateField RF AC) [FiniteDimensional RF K] where
  ids : List Ref
  marks : List (Quad Ref)
  Y : Ref→XYZ→ℝ
  real : FrameGraph ids marks Y
  thin : ThinLines ids Y
  quad : Quad Ref→Four Ref
  order : ∀e∈marks,Reorder (CapBall101.convert e) (quad e)
  role : Ref→Role
  aligned : ∀e∈marks,(quad e).Aligned role
  x : Ref→K
  y : Ref→K
  ratio : Quad Ref→K
  inc : ∀e∈marks,CapAffineSplit101.Incides x y (quad e)
  combo : ∀e∈marks,let z:=quad e
    x z.c=(1-ratio e)*x z.a+ratio e*x z.b ∧ y z.c=(1-ratio e)*y z.a+ratio e*y z.b
  positive : ∀e∈marks,0<sizeH (ffDiv K) (ratio e)
  away : ∀a∈ids,∀b∈ids,role a≠.D → role b≠.D → role a≠role b → x a≠x b
  inject : ∀a∈ids,∀b∈ids,role a≠.D → role b≠.D → x a=x b → y a=y b → a=b
  dirs : ∀a∈ids,∀b∈ids,role a=.D → role b=.D → y a=y b → a=b

def BoundedWindows :=
  ∀K:IntermediateField RF AC,∀[_f:FiniteDimensional RF K],
  ∀J:ℕ,∃N:ℕ,∀W:Window K,W.ids.length^2≤J*W.marks.length → W.marks.length≤N

def back (ν:Code) (M:Ref→Prop) (e:Quad Ref) :=
  if h:∃p,M p ∧ E ν p=e then h.choose else e.a

theorem right_inv (C:Core ν L M q) {e:Quad Ref} (he:e∈quads ν L M d D) :
    M (back ν M e) ∧ E ν (back ν M e)=e := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  have h : ∃p',M p' ∧ E ν p'=E ν p := ⟨p,T_mem C hp,rfl⟩
  rw [back,dif_pos h]
  exact h.choose_spec

theorem transport (C:Core ν L M q) (P:Realizable ν L M d) (Z:Fixed ν L M)
    [FiniteDimensional RF K] (ψ:Z.K→+*K)
    (test:∀z:Z.K,(∃c:ℂ,algebraMap ℂ K c=ψ z)→IsAlgebraic ℚ z) (D:ℕ) :
    ∃W:Window K,W.ids=B ν L d D ∧ W.marks=quads ν L M d D := by
  obtain ⟨Y,hy,thin⟩ := P D
  refine ⟨⟨B ν L d D,quads ν L M d D,Y,hy,thin,Z.quad ∘ back ν M,?_,Z.role,?_,
    ψ ∘ Z.x,ψ ∘ Z.y,ψ ∘ Z.rat ∘ back ν M,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro e he
    obtain ⟨hm,eq⟩ := right_inv C he
    have o := Z.order _ hm
    rw [eq] at o
    exact o
  · exact fun e he=>Z.aligned _ (right_inv C he).1
  · intro e he
    obtain ⟨b,h₁,h₂,h₃⟩ := Z.inc _ (right_inv C he).1
    exact ⟨ψ b, by simp [h₁],by simp [h₂],by simp [h₃]⟩
  · intro e he
    obtain ⟨h₁,h₂⟩ := Z.combo _ (right_inv C he).1
    simp [h₁,h₂]
  · intro e he
    apply Nat.pos_of_ne_zero
    intro hz
    exact Z.trans _ (right_inv C he).1 (test _ ((constant_iff K _).mp hz))
  · intro a ha b hb na nb ne eq
    exact Z.away _ (B_mem C.lim ha) _ (B_mem C.lim hb) na nb ne (ψ.injective eq)
  · intro a ha b hb na nb ex ey
    exact Z.inject _ (B_mem C.lim ha) _ (B_mem C.lim hb) na nb (ψ.injective ex) (ψ.injective ey)
  · intro a ha b hb na nb ey
    exact Z.dirs _ (B_mem C.lim ha) _ (B_mem C.lim hb) na nb (ψ.injective ey)

theorem contradiction (lim:BoundedWindows) (S:Sample ν L M d q k)
    (P:Realizable ν L M d) (Z:Fixed ν L M) : False := by
  let : Algebra.EssFiniteType ℚ Z.K := IntermediateField.essFiniteType_iff.mpr Z.fg
  obtain ⟨K,hK,ψ,test⟩ := finite_test Z.K
  obtain ⟨N,hN⟩ := lim K (k^3)
  obtain ⟨D,dD,dn,hu⟩ :=
    ((eventually_ge_atTop d).and ((eventually_ge_atTop (k*N+1)).and S.quad_density)).exists
  obtain ⟨W,wi,wm⟩ := transport S.core P Z ψ test D
  have hd : W.ids.length^2≤k^3*W.marks.length := by
    rw [wi,wm]
    calc (B ν L d D).length^2 ≤ (k*D)^2 := Nat.pow_le_pow_left (S.upper D dD) _
       _ = k^2*D^2 := by ring
       _ ≤ k^2*(k*(quads ν L M d D).length) := Nat.mul_le_mul_left _ hu
       _ = _ := by ring
  have h := hN W hd
  rw [wm] at h
  have hx := hu.trans (Nat.mul_le_mul_left k h)
  nlinarith

theorem physical (hn:CapRank101.PositiveRoots ℝ) (ha:Accumulates ℝ)
    (hc:CapOrder101.Complete ℝ) (group:NoDenseAdd V) (lim:BoundedWindows) :
    PhysicalAffine ℝ V := by
  by_contra hf
  obtain ⟨_,_,_,_,_,_,S,P,⟨Z⟩⟩ := from_bad hn ha hc group hf
  exact contradiction lim S P Z

end
end CapAuxWindow101

