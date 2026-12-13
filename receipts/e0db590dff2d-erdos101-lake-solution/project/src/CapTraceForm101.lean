import CapGridLift101
import CapAuxHeight101
import CapChordData101
namespace CapTraceForm101
open Filter Classical
noncomputable section

open CapVal101
set_option maxHeartbeats 1200000
abbrev Vec (K:Type) := XYZ→K

variable {K:Type} [Field K] {d e D:ℕ} {f g:Vec K→K}

inductive Form : ℕ → (Vec K→K) → Prop where
  | nil (d:ℕ) : Form d (fun _=>0)
  | c (a:K) : Form 0 (fun _=>a)
  | add {d:ℕ} {u v:Vec K→K} : Form d u → Form d v → Form d (fun x=>u x+v x)
  | mul {d:ℕ} (i:XYZ) {u:Vec K→K} : Form d u → Form (d+1) (fun x=>x i*u x)

theorem Form.one (i:XYZ) : Form 1 (fun x:Vec K=>x i) := by
  simpa using mul i (c (1:K))

theorem Form.times (h:Form d f) (t:Form e g) :
    Form (d+e) (fun x => f x*g x) := by
  induction h with
  | nil => simpa using (nil (_+e) (K:=K))
  | c a =>
    rw [zero_add]
    induction t with
    | nil => simp only [mul_zero];exact nil _
    | c b => exact c (a*b)
    | add _ _ i j => simp only [mul_add];exact i.add j
    | mul i _ j => simp only [mul_left_comm a];exact mul i j
  | add _ _ i j => simp only [add_mul];exact i.add j
  | mul i _ j => rw [Nat.add_right_comm];simp only [mul_assoc];exact mul i j

theorem Form.scale (h:Form d f) (a:K) : Form d (fun x=>a*f x) := by
  simpa only [zero_add] using (c a).times h
theorem Form.minus (h:Form d f) (t:Form d g) : Form d (fun x=>f x-g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (t.scale (-1))

theorem Form.mono (l:List XYZ) : Form l.length (fun x:Vec K=>word x l) := by
  induction l with
  | nil => exact c _
  | cons i l h => exact mul i h

theorem Form.sum {α:Type} (s:List α) (u:Vec K→α→K)
    (h:∀i∈s,Form d (fun x=>u x i)) : Form d (fun x=>fs s (u x)) := by
  induction s with
  | nil => exact nil _
  | cons i s ih =>
    simp only [fs_cons]
    exact (h i List.mem_cons_self).add (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)))

theorem Form.poly (l:Covec K (plane d).cols) :
    Form d (fun x=>l.val (liftRow (plane d) x)) := by
  conv => arg 2;ext x;rw [l.expand (plane d).nd]
  apply Form.sum
  intro i hi
  have h := mono ((plane d).mon i) (K:=K)
  rw [(plane d).degree i hi] at h
  simpa only [liftRow,mul_comm] using h.scale (l.val (basisRow K i))

theorem Form.strong (h:Form d f) (l:List XYZ) :
    ∃c:Covec K (plane (d+l.length)).cols,
      ∀x:Vec K,c.val (liftRow (plane (d+l.length)) x)= f x*word x l := by
  induction h generalizing l with
  | nil => exact ⟨⟨fun _=>0,by simp,by simp⟩,by simp⟩
  | c a =>
    obtain ⟨i,hi,hm⟩:=plane_full (0+l.length) l (by omega)
    refine ⟨⟨fun x=>a*x i,?_,?_⟩,?_⟩
    · intro x y c;simp only [replaceRow];ring
    · intro x hh;rw [hh i hi,mul_zero]
    intro x
    exact congrArg (a*·) (hm.map x).prod_eq
  | add _ _ i j =>
    obtain ⟨a,ha⟩:=i l
    obtain ⟨b,hb⟩:=j l
    refine ⟨⟨fun x=>a.val x+b.val x,?_,?_⟩,?_⟩
    · intro x y c;rw [a.sub,b.sub];ring
    · intro x h;rw [a.zero _ h,b.zero _ h,add_zero]
    intro x;dsimp;rw [ha,hb,add_mul]
  | @mul d i u _ ih =>
    rw [Nat.add_right_comm]
    obtain ⟨a,ha⟩:=ih (i::l)
    refine ⟨a,fun x=>?_⟩
    specialize ha x
    exact ha.trans (by simp [word];ring)

theorem Form.represent (h:Form d f) : ∃c:Covec K (plane d).cols,
    ∀x:Vec K,c.val (liftRow (plane d) x)=f x := by
  simpa [word] using h.strong []

theorem Form.const (h:Form d f) (hd:d=0) (x y:Vec K) : f x=f y := by
  induction h with
  | nil | c => rfl
  | add _ _ i j => exact congrArg₂ (·+·) (i hd) (j hd)
  | mul => contradiction

theorem Form.equation (h:Form d f) (pos:0<d) (cap:d≤D) {x:Vec K} (hn:f x≠0) :
    ∃g:Eqn K XYZ plane D,g.deg=d ∧ ∀z:Vec K,g.form.val (liftRow (plane g.deg) z)=f z := by
  obtain ⟨u,hu⟩:=h.represent
  exact ⟨⟨d,pos,cap,u,⟨_,by rw [hu];exact hn⟩⟩,rfl,hu⟩

def drop (L:Vec K→K) (q x:Vec K) : Vec K := fun i=> x i - q i*L x

theorem Form.divide (h:Form d f) {L:Vec K→K} (l:Form 1 L) (q:Vec K) :
    ∃g,Form (d-1) g ∧ ∀x,f x = f (drop L q x)+L x*g x := by
  induction h with
  | nil | c => exact ⟨_,nil _,by simp⟩
  | add _ _ i j =>
    obtain ⟨a,ha,ea⟩:=i
    obtain ⟨b,hb,eb⟩:=j
    refine ⟨_,ha.add hb,fun x=>?_⟩
    dsimp
    rw [ea x,eb x];ring
  | @mul n i u h ih =>
    have a:= h.scale (q i)
    rw [Nat.add_sub_cancel]
    by_cases hn:n=0
    · refine ⟨_,a,fun x=>?_⟩
      dsimp
      rw [h.const hn (drop L q x) x]
      unfold drop;ring
    obtain ⟨b,hb,eb⟩:=ih
    have t:= ((one i).minus (l.scale (q i))).times hb
    rw [show 1+(n-1)=n by omega] at t
    refine ⟨_,a.add t,fun x=>?_⟩
    dsimp
    rw [eb x]
    unfold drop;ring

theorem Form.hom (h:Form d f) (x:Vec K) (s:K) :
    f (fun i=>s*x i)=s^d*f x := by
  induction h with
  | nil | c => simp
  | add _ _ i j => dsimp;rw [i,j,mul_add]
  | mul _ _ j => dsimp;rw [j,pow_succ];ring

theorem Form.restrict (h:Form d f) (u v:Vec K) :
    ∃p:Polynomial K,p.natDegree≤d ∧ ∀t,p.eval t=f (fun i=>u i+t*v i) := by
  induction h with
  | nil => exact ⟨0,by simp,by simp⟩
  | c a => exact ⟨Polynomial.C a,by simp,by simp⟩
  | add _ _ i j =>
    obtain ⟨a,ha,ea⟩:=i
    obtain ⟨b,hb,eb⟩:=j
    exact ⟨a+b,(Polynomial.natDegree_add_le _ _).trans (max_le ha hb),by simp [ea,eb]⟩
  | mul i _ j =>
    obtain ⟨b,hb,eb⟩:=j
    let a:=Polynomial.C (u i)+Polynomial.X * Polynomial.C (v i)
    have ha:a.natDegree≤1 := (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
    exact ⟨a*b,(Polynomial.natDegree_mul_le).trans
      ((Nat.add_le_add ha hb).trans (by omega)),by intro t;simp [a,eb];exact Or.inl (mul_comm _ _)⟩

theorem Form.everywhere [Infinite K] (h:Form d f) (u v:Vec K) (s:Finset K)
    (large:d<s.card) (h0:∀t∈s,f (fun i=>u i+t*v i)=0) (a b:K) :
    f (fun i=>a*u i+b*v i)=0 := by
  obtain ⟨p,hp,ep⟩:=h.restrict u v
  have z:p=0:=p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f:=fun t:s=>t.1)
    Subtype.val_injective (fun t=>(ep t.1).trans (h0 _ t.2)) (by simpa using hp.trans_lt large)
  have all (r:K) (hr:r≠0) : f (fun i=>r*u i+b*v i)=0 := by
    have e : (fun i=>r*u i+b*v i)=(fun i=>r*(u i+(b/r)*v i)) := by
      ext i;field_simp
    rw [e,h.hom,← ep,z,Polynomial.eval_zero,mul_zero]
  obtain ⟨q,hq,eq⟩ := h.restrict (fun i=>b*v i) u
  have s' : (Set.univ : Set K).Infinite := Set.infinite_univ
  obtain ⟨w,hw,hcard⟩:=(s'.sdiff (Set.finite_singleton 0)).exists_subset_card_eq (d+1)
  have z':q=0:=q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f:=fun t:w=>t.1)
    Subtype.val_injective (fun t=>by rw [eq]; simpa only [add_comm] using all t.1 (hw t.2).2)
    (by simp [hcard];omega)
  have e := eq a
  rw [z',Polynomial.eval_zero] at e
  simpa only [add_comm] using e.symm


end
end CapTraceForm101
#print axioms CapTraceForm101.Form.poly
#print axioms CapTraceForm101.Form.strong
#print axioms CapTraceForm101.Form.equation
#print axioms CapTraceForm101.Form.divide
#print axioms CapTraceForm101.Form.everywhere
