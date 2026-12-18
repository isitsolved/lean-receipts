import Std
namespace Cubic3
set_option autoImplicit false
set_option maxHeartbeats 1500000
theorem good (r i p f n : Int)
    (hi : i=9+10*r) (hp : p=6+8*r) (hf : f=3*r)
    (hn : n=3*i-9-2*f-3*p) : n=0 := by omega

theorem node (h m f i p n : Int) (he : h ≥ 4) (hm : m ≥ 1)
    (hn : n = -3-h-2*f+3*(i-p))
    (hf : f % 2=1)
    (fo : m=1 → f≥5)
    (fc : m≥2 → ((h<2*m+1 ∧ f=h) ∨ (h=2*m+1 ∧ f≥h) ∨
       (h>2*m+1 ∧ f=2*m+1)))
    (ip : (h<2*m ∧ i=3*h+1 ∧ p=2*h) ∨
      (h>2*m ∧ i=6*m ∧
        ((h<3*m ∧ p=2*m+h) ∨ (h=3*m ∧ p≥5*m) ∨ (h>3*m ∧ p=5*m)))) :
    n=0 ∨ n ≤ -14 ∨ n= -9 ∨
      (n= -13 ∧ ((h=2*m+1 ∧ f=h+2) ∨ (h=2*m+2 ∧ m≥3) ∨
         (h=6 ∧ m=2 ∧ p=10))) := by
  by_cases a : m=1
  · have g := fo a
    clear fc fo
    right; left
    omega
  have g := fc (by omega)
  clear fc fo
  rcases ip with ⟨hl,hi,hp⟩|⟨hl,hi,hp⟩
  · left; omega
  rcases hp with ⟨hb,hp⟩|⟨hb,hp⟩|⟨hb,hp⟩
  · rcases g with ⟨hg,hf'⟩|⟨hg,hf'⟩|⟨hg,hf'⟩
    · omega
    · right
      by_cases r : f=h
      · right; left; omega
      by_cases t : f=h+2
      · right; right; omega
      left; omega
    · omega
  · omega
  · right; left; omega

theorem edge (h m i p n : Int) (he : h≥4) (hm : m≥1)
    (hn : n= -h+3*(i-p))
    (ip : (h>3*m ∧ i=4*m ∧ p=3*m) ∨
           (h<3*m ∧ i=m+h ∧ i<2*h ∧ p=h) ∨
           (h<3*m ∧ i≥2*h ∧ p=h) ∨ h=3*m)
    (sel : n=2 ∨ n= -11 ∨ n= -13) :
    h=3*m-n ∧ (n=2 → m≥2) := by omega

theorem scale (h e i p f n : Int)
    (hd : e=3+6*(-1)+h)
    (hn : n=3*(6+i)-9-(3+h)-2*f-3*(3+p)) :
    h=e+3 ∧ n= -3-h-2*f+3*(i-p) := by omega

theorem inner (a : Int) :
    let s:=3*a
    let N:=s^3-3*s^2-9*s+3
    let H:=s^3+13*s^2-9*s-13
    N=3*(9*a^3-9*a^2-9*a+1) ∧
    N+3*H=36*(3*a^3+9*a^2-3*a-1) := by grind

#print axioms good
#print axioms node
#print axioms edge
#print axioms scale
#print axioms inner
end Cubic3
