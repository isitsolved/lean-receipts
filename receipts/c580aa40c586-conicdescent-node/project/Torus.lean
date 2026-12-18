import Std
namespace NineTorus
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

-- Weight w = x/a on the special fibre. w=3 is -5/3 modulo 7.
def slope (w u : Nat) : Prop :=
  (w*(1+7-u)^2)%7=((1+7-u)^2+12*u)%7
instance (w u : Nat) : Decidable (slope w u) := by unfold slope; infer_instance

-- At t=0,1,infinity the weights -11,-2,25 reduce to 3,5,4.
theorem initial : ∀ i j : Fin 7,
    let w := i.val
    let u := j.val
    (w=3 ∨ w=5 ∨ w=4) → u≠0 → slope w u →
     (w=3 ∧ (u=3 ∨ u=5)) ∨ (w=5 ∧ u=6) ∨ (w=4 ∧ (u=2 ∨ u=4)) := by decide +kernel

theorem conic : ∀ i : Fin 7, (i.val^2+3)%7 ≠ (4*5^2:Nat)%7 := by decide +kernel

theorem finite : ∀ i : Fin 7, ∀ j : Fin 6, i.val ≠ 0 →
    slope 3 (i.val^j.val%7) →
     (i.val=3 ∨ i.val=5) ∧ (j.val=1 ∨ j.val=5) := by decide +kernel

theorem unit : ∀ i : Fin 7, i.val ≠ 0 → i.val^6%7=1 := by decide +kernel

theorem six (i : Fin 7) (n : Nat) (nz : i.val≠0) : i.val^n%7=i.val^(n%6)%7 := by
  calc
    _ = i.val^(n%6+6*(n/6))%7 := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (i.val^6),unit i nz]
      simp

theorem multiple (w i : Fin 7) (n : Nat) (nz : i.val≠0)
    (hw : w.val=3 ∨ w.val=5 ∨ w.val=4) (ht : slope w.val i.val)
    (edge : slope 3 (i.val^n%7)) :
    w.val=3 ∧ (n%6=1 ∨ n%6=5) ∧ n%2=1 := by
  rw [six i n nz] at edge
  obtain ⟨hu,hn⟩ := finite i ⟨n%6,by omega⟩ nz edge
  have B := initial w i hw nz ht
  change n%6=1 ∨ n%6=5 at hn
  omega

theorem oddThree (n : Nat) (hn : n%2=1) : 2^n%3=2 := by
  calc
    _ = 2^(1+2*(n/2))%3 := by rw [←hn,Nat.mod_add_div]
    _ = _ := by
      rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (2^2)]
      change (2%3*(1^(n/2)%3))%3=2
      simp

#print axioms initial
#print axioms conic
#print axioms finite
#print axioms unit
#print axioms six
#print axioms multiple
#print axioms oddThree
end NineTorus
