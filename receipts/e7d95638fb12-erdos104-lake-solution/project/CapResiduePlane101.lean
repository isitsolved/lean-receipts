import CapComplexCycles101
import CapLedger101

/- For the fixed function field each residue is actually the field
of height-zero constants. No embedding of an arbitrary large field in
the complex numbers is assumed. -/
namespace CapProjectionIX101
open Lean.Grind Classical CapVal101 CapWindowIX101 CapAD101
open CapReduction101 (atom red red_eq red_iff red_mul red_sub red_deep)
open CapSector101 (Plane)
noncomputable section
set_option maxHeartbeats 2000000
variable {F R ω α : Type} [Field F] [Field R] {v : ω → Place F} {d : Divisors v}
  {k : Scalars d R} {x y : F} {w : ω} {a b : R}


theorem constant_at (hx : sizeH d x=0) (w : ω) : At (v w) x 0 := by
  by_cases h : x=0
  · exact Or.inl h
  exact Or.inr (Int.le_of_eq (zero_height_orders d h hx w).symm)

theorem constant_red_inj (hx : sizeH d x=0) (hy : sizeH d y=0)
    (he : red (v w) x=red (v w) y) : x=y := by
  have ht := (red_iff (constant_at hx w) (constant_at hy w)).mp he
  by_cases h : x-y=0
  · grind
  have hh := ht.resolve_left h
  have hs := sizeH_sub d x y
  have hz := zero_height_orders d h (by omega) w
  omega

theorem constant_lift (res : ConstantResidue d) (w : ω) (u : CapReduction101.K (v w)) :
    ∃ x, sizeH d x=0 ∧ red (v w) x=u := by
  by_cases he : u=0
  · exact ⟨0,sizeH_zero d,(CapReduction101.red_zero _).trans he.symm⟩
  induction u using Quotient.inductionOn with
  | _ a =>
    have hp := CapResidue101.precise_of_gap a.2 (fun h => he (CapReduction101.zero_iff.mpr h))
    obtain ⟨x,hx,ht⟩ := res w a.val 1 hp.nz (by grind) (hp.value.trans (v w).one.symm)
    rw [hp.value,show a.val-x*1=a.val-x by grind] at ht
    refine ⟨x,hx,?_⟩
    have he' := (red_iff a.2 (constant_at hx w)).mpr ht
    rw [red_eq a.2] at he'
    exact he'.symm

def Scalars.encode (k : Scalars d R) (w : ω) (p : R × R) : CapReduction101.K (v w) :=
  red (v w) (k.map p.1+k.I*k.map p.2)

theorem Scalars.encode_bij (k : Scalars d R) (res : ConstantResidue d) (w : ω)
    (u : CapReduction101.K (v w)) : ∃ p, k.encode w p=u := by
  obtain ⟨x,hx,he⟩ := constant_lift res w u
  obtain ⟨a,b,rfl⟩ := k.split x hx
  exact ⟨(a,b),he⟩

theorem Scalars.encode_inj (k : Scalars d R) {p q : R × R}
    (he : k.encode w p=k.encode w q) : p=q := by
  have h := constant_red_inj (k.const p.1 p.2) (k.const q.1 q.2) he
  have ht : k.map (p.1-q.1)+k.I*k.map (p.2-q.2)=0 := by
    rw [k.sub,k.sub]; grind
  obtain ⟨h₁,h₂⟩ := k.separate _ _ ht
  exact Prod.ext (by grind) (by grind)

theorem Scalars.enc_sub (k : Scalars d R) (w : ω) (p q : R × R) :
    k.encode w (p.1-q.1,p.2-q.2)=k.encode w p-k.encode w q := by
  unfold encode
  rw [←red_sub (constant_at (k.const p.1 p.2) w) (constant_at (k.const q.1 q.2) w)]
  congr 1
  simp only [k.sub]
  grind

theorem Scalars.enc_mul (k : Scalars d R) (w : ω) (p q : R × R) :
    k.encode w (p.1*q.1-p.2*q.2,p.2*q.1+p.1*q.2)=k.encode w p*k.encode w q := by
  unfold encode
  rw [←red_mul (constant_at (k.const p.1 p.2) w) (constant_at (k.const q.1 q.2) w)]
  congr 1
  simp only [k.sub,k.mul,k.add]
  have := k.sq
  grind

def Scalars.residuePlane (k : Scalars d R) (res : ConstantResidue d) (w : ω) :
    Plane (CapReduction101.K (v w)) R := by
  let g := fun u => Classical.choose (k.encode_bij res w u)
  have hg (u) : k.encode w (g u)=u := Classical.choose_spec (k.encode_bij res w u)
  have sub (x y) : g (x-y)=((g x).1-(g y).1,(g x).2-(g y).2) := by
    apply k.encode_inj (w:=w)
    rw [hg,k.enc_sub,hg,hg]
  have mul (x y) : g (x*y)=((g x).1*(g y).1-(g x).2*(g y).2,
      (g x).2*(g y).1+(g x).1*(g y).2) := by
    apply k.encode_inj (w:=w)
    rw [hg,k.enc_mul,hg,hg]
  refine ⟨fun u => (g u).1, fun u => (g u).2, fun x y => congrArg Prod.fst (sub x y),
    fun x y => congrArg Prod.snd (sub x y),fun x y => congrArg Prod.fst (mul x y),
    fun x y => congrArg Prod.snd (mul x y),?_⟩
  intro x y h₁ h₂
  have he : g x=g y := Prod.ext h₁ h₂
  exact (hg x).symm.trans ((congrArg (k.encode w) he).trans (hg y))

end
end CapProjectionIX101
#print axioms CapProjectionIX101.constant_lift
#print axioms CapProjectionIX101.Scalars.encode_inj
#print axioms CapProjectionIX101.Scalars.residuePlane
