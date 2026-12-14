import Algebra
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
namespace Trip.A486
def coeff : Nat → Vec
 | 0 => (1,0,0)
 | i+1 => let (a,b,c) := coeff i
          (c,a-83*c,b+103*c)
theorem expansion (i : Nat) :
    pow i = ma (ms (coeff i).1 I)
      (ma (ms (coeff i).2.1 Y) (ms (coeff i).2.2 (Y ⬝ Y))) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow,ih,coeff,sumR,sumR,scaleR,scaleR,scaleR]
    generalize coeff i = v
    obtain ⟨a,b,c⟩ := v
    simp only [ma,ms,vm,va,Y,mm,tr,ap,row,I,Prod.mk.injEq]
    grind
def mark (g : Nat → Int) : List Int → Nat → List Int
 | [],_ => []
 | a::r,i => a*g i :: mark g r (i+1)
def van : Nat → List Int → Bool
 | 0,r => r.sum == 0
 | d+1,r => van d (mark (fun i => (coeff i).1) r 0) &&
            van d (mark (fun i => (coeff i).2.1) r 0) &&
            van d (mark (fun i => (coeff i).2.2) r 0)
def zv : Vec := (0,0,0)
def vsum (g : Nat → Vec) : List Int → Nat → Vec
 | [],_ => zv
 | a::r,i => va (vm a (g i)) (vsum g r (i+1))
def Holds (d : Nat) (g : Nat → Vec) := ∀ r, van d r = true → vsum g r 0 = zv
theorem hconst (x : Vec) : Holds 0 (fun _ => x) := by
  have t (r : List Int) (i : Nat) : vsum (fun _ => x) r i = vm r.sum x := by
    induction r generalizing i with
    | nil => simp [vsum,zv,vm]
    | cons a r ih => rw [vsum,ih,List.sum_cons]; simp [va,vm,Int.add_mul]
  intro r hr
  simp only [van,beq_iff_eq] at hr
  rw [t,hr]; simp [vm,zv]
theorem hfixed (m : Mat) {d : Nat} {g : Nat → Vec} (h : Holds d g) :
    Holds d (fun i => ap m (g i)) := by
  have t (r : List Int) (i : Nat) : vsum (fun j => ap m (g j)) r i = ap m (vsum g r i) := by
    induction r generalizing i with
    | nil => simp [vsum,zv,ap,row]
    | cons a r ih => rw [vsum,vsum,EvAdd,EvScale,ih]
  intro r hr
  rw [t,h r hr]; simp [ap,row,zv]
theorem hplus {d : Nat} {g : Nat → Vec} (h : Holds d g) :
    Holds (d+1) (fun i => ap (pow i) (g i)) := by
  let c₁ := fun i => (coeff i).1
  let c₂ := fun i => (coeff i).2.1
  let c₃ := fun i => (coeff i).2.2
  have t (r : List Int) (i : Nat) :
      vsum (fun j => ap (pow j) (g j)) r i =
      va (vsum g (mark c₁ r i) i) (va (vsum (fun j => ap Y (g j)) (mark c₂ r i) i)
         (vsum (fun j => ap (Y ⬝ Y) (g j)) (mark c₃ r i) i)) := by
    induction r generalizing i with
    | nil => rfl
    | cons a r ih =>
      rw [vsum,ih,mark,mark,mark,vsum,vsum,vsum,expansion i,EvSum,EvSum,EvSm,EvSm,EvSm,evI]
      simp only [va,vm,c₁,c₂,c₃,Prod.mk.injEq]; grind
  intro r hr
  simp only [van,Bool.and_eq_true] at hr
  rw [t,h _ hr.1.1,hfixed Y h _ hr.1.2,hfixed (Y ⬝ Y) h _ hr.2]
  rfl
theorem hshift (k : Nat) {d : Nat} {g : Nat → Vec} (h : Holds d g) :
    Holds (d+1) (fun i => ap (pow (k+i)) (g i)) := by
  simp only [power_add,evmm]
  exact hplus (hfixed _ h)
def sumTerms (f : Nat → Int) : List Int → Nat → Int
 | [],_ => 0
 | a::r,i => a*f i + sumTerms f r (i+1)
theorem scalar {d : Nat} {g : Nat → Vec} (v : Vec) (h : Holds d g)
    {r : List Int} (hr : van d r = true) :
    sumTerms (fun i => pair (g i) v) r 0 = 0 := by
  have t (l : List Int) (i : Nat) :
      sumTerms (fun j => pair (g j) v) l i = pair (vsum g l i) v := by
    induction l generalizing i with
    | nil => simp [sumTerms,vsum,zv,pair,row]
    | cons a l ih => rw [sumTerms,ih,vsum,pairAdd,pairScale]
  rw [t,h _ hr]; simp [pair,row,zv]

def poly1 : List Int := [-1,83,-103,1]
theorem van1 : van 1 poly1 = true := by decide +kernel
def poly2 : List Int := [1,-6786,698875,-1630320,873555,-10526,1]
theorem van2 : van 2 poly2 = true := by decide +kernel
def poly3 : List Int := [1,-554690,4670581625,-899580189740,40750445180830,-115231824967952,77111595627990,-1744427137300,9122534865,-1075630,1]
theorem van3 : van 3 poly3 = true := by decide +kernel
def poly4 : List Int := [-1,45340395,-31206308564585,491374492463629775,-1820374623704262202885,424960362395031948880703,-24035348694218191649869165,99173896903448103909213395,-123967896161125054072036675,46934961625181941396199345,-1287507892333648907894203,8409244572176406911645,-1861487255151458935,95260838967525,-109916335,1]
theorem van4 : van 4 poly4 = true := by decide +kernel
#print axioms van4
end Trip.A486
