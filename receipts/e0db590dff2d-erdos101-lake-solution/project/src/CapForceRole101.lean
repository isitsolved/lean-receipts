import CapCurveRegular101
import CapFreeCount101

namespace CapForceRole101
open CapImplicit101 CapGridData101 CapArc101 CapGridRecord101 CapSmooth101 CapCurveRegular101
open CapRay101 CapFreeCount101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι:Type} {n J D d k:ℕ} {E F:Finset ι} {role:Fin 4→ι→ℝ} {A X P:ι→ℝ} {Y:ℝ→ℝ}

def count (E:Finset ι) (P:ι→ℝ) (x:ℝ) := (E.filter (fun e=>P e=x)).card

theorem trim (den:n^2≤J*E.card) (size:(E.image P).card≤n) :
    ∃F⊆E,n^2≤2*J*F.card ∧ ∀x∈F.image P,n≤2*J*count E P x := by
  let large:=fun e=>n≤2*J*count E P (P e)
  let F:=E.filter large
  let G:=E.filter (fun e=>¬large e)
  refine ⟨F,Finset.filter_subset _ _,?_,?_⟩
  · have tot:F.card+G.card=E.card:=Finset.card_filter_add_card_filter_not _
    have sz:(G.image P).card≤n:=(Finset.card_le_card
      (Finset.image_mono P (show G⊆E from Finset.filter_subset _ _))).trans size
    have small:2*J*G.card≤n^2:=calc
      _ = ∑x∈G.image P,2*J*count G P x := by
        rw [←Finset.mul_sum]
        congr 1
        exact Finset.card_eq_sum_card_fiberwise (f:=P) (fun _ he=>Finset.mem_image_of_mem _ he)
      _ ≤ ∑_∈G.image P,n := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
        have hn:¬n≤2*J*count E P (P e):=(Finset.mem_filter.mp he).2
        apply le_trans _ (le_of_not_ge hn)
        exact Nat.mul_le_mul_left _ (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
      _ = (G.image P).card*n:=by simp
      _ ≤ n^2:=by rw [sq];exact Nat.mul_le_mul_right _ sz
    rw [←tot] at den
    nlinarith only [den,small]
  intro x hx
  obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
  exact (Finset.mem_filter.mp he).2
theorem lift (W:Finset ℝ) (hW:n≤k*W.card) (h:∀x∈W,n≤J*count E P x) :
    n^2≤k*J*(E.filter (fun i=>P i∈W)).card := by
  let F:=E.filter (fun i=>P i∈W)
  have mass:W.card*n≤J*F.card:=calc
    _ = ∑_∈W,n:=by simp
    _ ≤ ∑x∈W,J*count F P x := by
      apply Finset.sum_le_sum
      intro x hx
      apply le_trans (h x hx)
      apply Nat.mul_le_mul_left
      apply Finset.card_le_card
      intro e he
      obtain ⟨h₁,h₂⟩:=Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h₁,by rw [h₂];exact hx⟩,h₂⟩
    _ = J*F.card:=by
      rw [←Finset.mul_sum]
      congr 1
      exact (Finset.card_eq_sum_card_fiberwise (s:=F) (f:=P) (t:=W)
        (fun _ he=>(Finset.mem_filter.mp he).2)).symm
  rw [sq,Nat.mul_assoc]
  exact (Nat.mul_le_mul_right n hW).trans (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ mass)
theorem force_role (D J:ℕ) (hj:0<J) : ∃d K N:ℕ,0<K ∧
    ∀{ι:Type} {n:ℕ} {E:Finset ι} {role:Fin 4→ι→ℝ} {A:ι→ℝ} {Y:ℝ→ℝ},
    N≤n → Record D n E role A Y → n^2≤J*E.card → Ready D E (role 1) A Y →
    ∀p:Fin 4,0≠p → 1≠p → ∃G⊆E,n^2≤K*G.card ∧ OnRole d G (role p) Y := by
  obtain ⟨d,k,N,hk,run⟩:=CapFreeCount101.force D (2*J) (by omega)
  refine ⟨d,k*(2*J),N,Nat.mul_pos hk (by omega),?_⟩
  intro ι n E role A Y large h den ready p xz zp
  obtain ⟨F,sub,den',thick⟩:=trim den (h.size p)
  have r:=restrict h sub
  have inp:=r.input den' p xz zp
  obtain ⟨f,_,deg,ok⟩:=ready.sub sub
  let sight:Sight D F (role 0) (role 1) (role p) A Y :=
    ⟨f,deg,jet Y f,fun _=>rfl,fun _=>rfl,fun e he=>(ok e he).1,
    fun e he=>⟨r.diff _ _ (Ne.symm xz) e he,r.diff 1 0 (by decide) e he,
      r.diff _ _ zp e he,(r.line p 0 e he).symm,(r.line 1 0 e he).symm,
      (ok e he).2.2⟩⟩
  obtain ⟨g,nz,deg',mass⟩:=run large inp sight (r.thin 1)
  let W:=(F.image (role p)).filter (fun x=>ev g x (Y x)=0)
  have risen:=CapForceRole101.lift (E:=E) (P:=role p) (J:=2*J) W mass
    (fun x hx=>thick x (Finset.mem_filter.mp hx).1)
  exact ⟨E.filter (fun e=>role p e∈W),Finset.filter_subset _ _,risen,
    g,nz,deg',fun _ he=>(Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2⟩
theorem all_ready (D J:ℕ) : ∃d K N:ℕ,0<K ∧
    ∀{ι:Type} {n:ℕ} {E:Finset ι} {role:Fin 4→ι→ℝ} {A:ι→ℝ} {Y:ℝ→ℝ},
    N≤n → Record D n E role A Y → n^2≤J*E.card →
    ∃G⊆E,n^2≤K*G.card ∧ ∀i:Fin 4,Ready d G (role i) A Y := by
  obtain ⟨a,na,ha,ra⟩:=regularize D J
  obtain ⟨d₂,b,nb,hb,rb⟩:=force_role D a ha
  obtain ⟨d₃,c,nc,_,rc⟩:=force_role D b hb
  obtain ⟨u,nu,_,ru⟩:=regularize D c
  obtain ⟨v,nv,_,rv⟩:=regularize d₂ u
  obtain ⟨w,nw,hw,rw⟩:=regularize d₃ v
  refine ⟨D+d₂+d₃,w,na+nb+nc+nu+nv+nw,hw,?_⟩
  intro ι n E role A Y large h den
  obtain ⟨Ea,sa,da,one⟩:=ra (by omega : na≤n) h den 1 (h.curve 1 (by decide))
  have h₁:=restrict h sa
  obtain ⟨Eb,sb,db,two⟩:=rb (by omega : nb≤n) h₁ da one 2 (by decide) (by decide)
  have h₂:=restrict h₁ sb
  obtain ⟨Ec,sc,dc,three⟩:=rc (by omega : nc≤n) h₂ db (one.sub sb) 3 (by decide) (by decide)
  have h₃:=restrict h₂ sc
  obtain ⟨Eu,su,du,zero⟩:=ru (by omega : nu≤n) h₃ dc 0 (h₃.curve 0 (by decide))
  have h₄:=restrict h₃ su
  obtain ⟨Ev,sv,dv,left⟩:=rv (by omega : nv≤n) h₄ du 2 (two.sub (su.trans sc))
  have h₅:=restrict h₄ sv
  obtain ⟨Ew,sw,dw,right⟩:=rw (by omega : nw≤n) h₅ dv 3 (three.sub (sv.trans su))
  have s₀:=sw.trans sv
  have s₁:=((s₀.trans su).trans sc).trans sb
  refine ⟨Ew,s₁.trans sa,dw,?_⟩
  intro i
  have eq:i=0 ∨ i=1 ∨ i=2 ∨ i=3:=by omega
  rcases eq with rfl|rfl|rfl|rfl
  · exact (zero.sub s₀).widen (by omega)
  · exact (one.sub s₁).widen (by omega)
  · exact (left.sub sw).widen (by omega)
  exact right.widen (by omega)
end
end CapForceRole101
#print axioms CapForceRole101.trim
#print axioms CapForceRole101.lift
#print axioms CapForceRole101.force_role
#print axioms CapForceRole101.all_ready
