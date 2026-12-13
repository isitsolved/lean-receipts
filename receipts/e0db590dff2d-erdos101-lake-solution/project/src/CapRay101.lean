import CapConic101

namespace CapRay101
open CapImplicit101 CapConic101 CapFlex101 Filter
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {β K F:Type} [Field K] [Field F] [Algebra K F]
    {D:Derivation K F F} {p q x y m:F} {z:Jet F}

structure Ray (p q x y m:F) (z:Jet F) : Prop where
  ne : p≠x
  nz : z.x≠x
  far : z.x≠p
  slope : q-y=m*(p-x)
  mid : z.y-y=m*(z.x-x)
  transverse : z.u≠m

theorem Ray.base (h:Ray p q x y m z) : z.y-q=m*(z.x-p) := by
  linear_combination h.mid - h.slope

theorem Ray.motion (h:Ray p q x y m z) (hz:Travels D z)
    (dx:D x=0) (dy:D y=0) : D q=m*D p ↔ D z.x=0 := by
  have e:=congrArg D h.slope
  have f:=congrArg D h.mid
  rw [map_sub,Derivation.leibniz,map_sub,dx,dy,smul_eq_mul,smul_eq_mul] at e
  rw [map_sub,Derivation.leibniz,map_sub,dx,dy,smul_eq_mul,smul_eq_mul,hz.1] at f
  constructor
  · intro g
    have dm : D m=0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr h.ne)
      linear_combination g - e
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.transverse)
    rw [dm] at f
    linear_combination f
  intro g
  have dm : D m=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.nz)
    rw [g] at f
    linear_combination -f
  rw [dm] at e
  linear_combination e

def coefficients (p q r s A B C W:F) : Six F :=
  ![p*C*r+q*W*r-p*A*s-q*B*s,
    -C*r-p*C-q*W+A*s,
    -W*r+p*A+q*B+B*s,
    C,W-A,-B]

theorem expansion (p q r s A B C W a b:F) :
    form (coefficients p q r s A B C W) a b =
      ((a-p)*C+(b-q)*W)*(a-r)-((a-p)*A+(b-q)*B)*(b-s) := by
  simp [coefficients,form]
  ring

theorem scalar {r s A B C W:F} (ne:p≠r) (h:coefficients p q r s A B C W=0) :
    B=0 ∧ W=0 := by
  have eb : -B=0 := congrFun h 5
  have ew : W-A=0 := congrFun h 4
  have ex : -W*r+p*A+q*B+B*s=0 := congrFun h 2
  refine ⟨neg_eq_zero.mp eb,?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination ex + p*ew + (q+s)*eb

abbrev I := Fin 69

def Rigid (p q:F) (z:I→Jet F) :=
  ∀c:Six F,form c p q=0→(∀i,form c (z i).x (z i).y=0)→c=0

theorem no_two {r s:F} {m n:I→F} (z:I→Jet F) (ne:p≠r)
    (h:Rigid p q z)
    (left:∀i,(z i).y-q=m i*((z i).x-p))
    (right:∀i,(z i).y-s=n i*((z i).x-r))
    (agree:∀ (δ:Derivation K F F) (i:I),δ q=m i*δ p ↔ δ s=n i*δ r)
    (d e:Derivation K F F) (dx:d p=1) (dy:d q=0) (ex:e p=0) (ey:e q=1) :
    False := by
  let c:=coefficients p q r s (d r) (e r) (d s) (e s)
  have hp : form c p q=0 := by rw [expansion];ring
  have hz (i:I) : form c (z i).x (z i).y=0 := by
    have a := (agree (d + m i • e) i).mp (by simp [dx,dy,ex,ey])
    simp only [Derivation.add_apply,Derivation.smul_apply,smul_eq_mul] at a
    rw [expansion,left,right]
    linear_combination ((z i).x-p)*((z i).x-r)*a
  obtain ⟨er,es⟩:=scalar ne (h c hp hz)
  have k := (agree e 0).mpr (by rw [er,es,mul_zero])
  rw [ey,ex,mul_zero] at k
  exact one_ne_zero k

theorem ray_lift {u:Ultrafilter β} {p q x y m:β→ℝ} {z:β→Jet ℝ}
    (h:∀b,Ray (p b) (q b) (x b) (y b) (m b) (z b)) :
    Ray (g u p) (g u q) (g u x) (g u y) (g u m) (liftJet u z) :=
  ⟨diff (u:=u) (fun b=>(h b).ne),diff (u:=u) (fun b=>(h b).nz),
    diff (u:=u) (fun b=>(h b).far),same (u:=u) (fun b=>(h b).slope),
    same (u:=u) (fun b=>(h b).mid),diff (u:=u) (fun b=>(h b).transverse)⟩

theorem rigid_lift {u:Ultrafilter β} {p q:β→ℝ} {z:β→I→Jet ℝ}
    (h:∀b,Rigid (p b) (q b) (z b)) :
    Rigid (g u p) (g u q) (fun i=>liftJet u (fun b=>z b i)) := by
  intro c hp hz
  have rep (i:Fin 6) : ∃f:β→ℝ,g u f=c i := by
    induction c i using Germ.inductionOn with
    | _ f => exact ⟨f,rfl⟩
  choose t ht using rep
  let a := fun b (i:Fin 6)=>t i b
  rw [show c=(fun i=>g u (t i)) from (funext ht).symm] at hp hz ⊢
  have h₁ : ∀ᶠ b in (u:Filter β),form (a b) (p b) (q b)=0 := Germ.coe_eq.mp hp
  have h₂ : ∀ᶠ b in (u:Filter β),∀i,form (a b) (z b i).x (z b i).y=0 :=
    eventually_all.mpr (fun i=>Germ.coe_eq.mp (hz i))
  funext i
  apply Germ.coe_eq.mpr
  filter_upwards [h₁,h₂] with b k l
  exact congrFun (h b _ k l) i

abbrev Ends := I → (ℝ×ℝ)×(ℝ×ℝ)

structure Scene (d:ℕ) where
  f : Poly
  deg : f.totalDegree≤d
  w : Ends
  p : ℝ
  q : ℝ
  r : ℝ
  s : ℝ
  m : I→ℝ
  n : I→ℝ
  z : I→Jet ℝ
  regular : ∀i,Regular f (z i)
  left : ∀i,Ray p q (w i).1.1 (w i).1.2 (m i) (z i)
  right : ∀i,Ray r s (w i).2.1 (w i).2.2 (n i) (z i)
  ne : p≠r
  rigid : Rigid p q z

def spec {d:ℕ} (w:Scene d) : {f:Poly // f.totalDegree≤d} × Ends := (⟨w.f,w.deg⟩,w.w)

theorem center_curve (d:ℕ) : Covered (@spec d) (fun w=>atXY w.p w.q) := by
  apply cover
  intro U axes
  obtain ⟨D,hD⟩:=axes false
  obtain ⟨E,hE⟩:=axes true
  let m:=fun i=>g U (fun w:Scene d=>w.m i)
  let n:=fun i=>g U (fun w:Scene d=>w.n i)
  let z:=fun i=>liftJet U (fun w:Scene d=>w.z i)
  have l (i:I) := ray_lift (u:=U) (fun w:Scene d=>w.left i)
  have r (i:I) := ray_lift (u:=U) (fun w:Scene d=>w.right i)
  apply no_two (p:=g U Scene.p) (q:=g U Scene.q) (r:=g U Scene.r) (s:=g U Scene.s)
    (m:=m) (n:=n) z (diff (fun w:Scene d=>w.ne)) (rigid_lift (fun w:Scene d=>w.rigid))
    (fun i=>(l i).base) (fun i=>(r i).base) _ D E
    (by simpa [values,atXY] using hD false)
    (by simpa [values,atXY] using hD true)
    (by simpa [values,atXY] using hE false)
    (by simpa [values,atXY] using hE true)
  intro δ i
  have ht : Travels δ (z i) :=
    travels δ (fun w:Scene d=>w.z i) (fun a=>a.1.val) (fun a=>a.1.property)
      (fun w=>w.regular i)
  exact ((l i).motion ht (fixed U spec δ (fun a=>(a.2 i).1.1))
    (fixed U spec δ (fun a=>(a.2 i).1.2))).trans
    ((r i).motion ht (fixed U spec δ (fun a=>(a.2 i).2.1))
      (fixed U spec δ (fun a=>(a.2 i).2.2))).symm
end
end CapRay101
#print axioms CapRay101.Ray.motion
#print axioms CapRay101.no_two
#print axioms CapRay101.rigid_lift
#print axioms CapRay101.center_curve
