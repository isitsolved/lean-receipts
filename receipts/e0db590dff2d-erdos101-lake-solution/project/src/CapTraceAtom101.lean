import CapTraceForm101
namespace CapTraceAtom101
open Filter Classical
noncomputable section

open CapVal101 CapTraceForm101
set_option maxHeartbeats 1200000
variable {K V:Type} [Field K] {d D:ℕ} {c:ℕ→K} {X:V→Vec K} {S:List V}
  {f:Vec K→K}

section
open CapGridLift101 (expn cons_exp)
open MvPolynomial
theorem eval_exp (l:List XYZ) (x:Vec K) (a:K) :
    eval x (monomial (expn l) a) = word x l*a := by
  induction l with
  | nil =>
    have eq : expn []=0 := by ext; simp [expn]
    rw [eq,← C_apply,eval_C];simp [word]
  | cons i l ih =>
    rw [cons_exp,← one_mul a,← monomial_mul,← MvPolynomial.X,map_mul,eval_X,ih]
    simp [word,mul_assoc]

def hom (d:ℕ) (c:ℕ→K) :=
  ∑j∈(plane d).cols.toFinset,monomial (expn ((plane d).mon j)) (c j)

theorem hom_nz (h:∃j∈(plane d).cols,c j≠0) : hom d c≠0 := by
  obtain ⟨i,hi,hc⟩ := h
  intro e
  let s := expn ((plane d).mon i)
  have main : coeff s (hom d c) = c i := by
    rw [hom,coeff_sum]
    rw [Finset.sum_eq_single_of_mem i (List.mem_toFinset.mpr hi)]
    · rw [coeff_monomial,if_pos rfl]
    intro j hj ne
    rw [coeff_monomial,if_neg]
    intro eq
    apply ne
    apply plane_unique d j i (List.mem_toFinset.mp hj) hi
    apply List.perm_iff_count.mpr
    intro k
    exact congrArg (fun (s:XYZ→₀ℕ) => s k) eq
  exact hc (by rw [←main,e,coeff_zero])

theorem hom_eval (x:Vec K) : eval x (hom d c)=poly101 d c x := by
  unfold hom poly101 fs
  rw [map_sum,List.sum_toFinset _ (plane d).nd]
  simp only [eval_exp]
end

def val (j:Eqn K XYZ plane D) (z:Vec K) : K := j.form.val (liftRow (plane j.deg) z)

theorem form (j:Eqn K XYZ plane D) : Form j.deg (val j) := Form.poly _

theorem live [Infinite K] (j:Eqn K XYZ plane D) : ∃x,val j x ≠ 0 := by
  let c:=fun i=>j.form.val (basisRow K i)
  obtain ⟨x,hx⟩:=j.nz
  have hn : hom j.deg c ≠ 0 := hom_nz (cov_basis j.form hx)
  by_contra! h
  apply hn
  apply MvPolynomial.funext
  intro y
  rw [hom_eval,map_zero]
  have hh:=h y
  rw [val,j.form.expand (plane j.deg).nd] at hh
  exact hh

theorem unsplit [Infinite K] (j:Atom S X plane D) {L:Vec K→K} (l:Form 1 L) (q:Vec K)
    (u v:Vec K) (span:∀x,∃a b:K,drop L q x=fun i=>a*u i+b*v i)
    (s:Finset K) (large:j.1.deg<s.card) (h0:∀t∈s,val j.1 (fun i=>u i+t*v i)=0) :
    j.1.deg=1 ∧ ∀x,val j.1 x=0 ↔ L x=0 := by
  obtain ⟨x,hx⟩:=live j.1
  obtain ⟨g,hg,eq⟩:=(form j.1).divide l q
  have full (z:Vec K) : val j.1 z=L z*g z := by
    obtain ⟨a,b,he⟩:=span z
    exact (eq z).trans (by rw [he,(form j.1).everywhere u v s large h0,zero_add])
  rw [full] at hx
  have hl:=left_ne_zero_of_mul hx
  have hn:=right_ne_zero_of_mul hx
  have a:=j.1.pos
  have b:=j.1.cap
  have hd:j.1.deg=1:=by
    by_contra h
    obtain ⟨p,hp,pf⟩:=l.equation (D:=D) (by omega) (by omega) hl
    obtain ⟨r,hr,rf⟩:=hg.equation (D:=D) (by omega) (by omega) hn
    apply j.property
    refine ⟨p,r,by omega,?_⟩
    intro i _ hi
    change val j.1 (X i)=0 at hi
    rw [full] at hi
    simpa only [zeros,ev,pf,rf] using mul_eq_zero.mp hi
  refine ⟨hd,fun z=>?_⟩
  rw [full,hg.const (by omega) z x,mul_eq_zero]
  exact or_iff_left hn

abbrev affine (t x y:K) : Vec K := ![x-t*y,y,1]
abbrev dir (y:K) : Vec K := ![1,y,0]

theorem directions [Infinite K] (j:Atom S X plane D) (s:Finset K)
    (h:∀t∈s,val j.1 (dir t)=0) {z:Vec K} (hz:val j.1 z=0) (h2:z 2≠0) :
    s.card≤j.1.deg := by
  by_contra! big
  have b:=unsplit j (Form.one 2) ![0,0,1] ![1,0,0] ![0,1,0]
  have sp (x:Vec K) : ∃a b:K,drop (fun x=>x 2) ![0,0,1] x=fun i=>a*![1,0,0] i+b*![0,1,0] i := by
    refine ⟨x 0,x 1,?_⟩
    ext i;fin_cases i <;> simp [drop]
  have e (t:K) : (fun i=>![1,0,0] i+t*![0,1,0] i) = dir t := by
    ext i;fin_cases i <;> simp [dir]
  exact h2 ((b sp s big (fun t ht=>by rw [e];exact h t ht)).2 z |>.mp hz)

theorem line [Infinite K] (j:Atom S X plane D) (t m b:K) (s:Finset K)
    (large:j.1.deg<s.card) (h:∀x∈s,val j.1 (affine t x (m*x+b))=0) :
    j.1.deg=1 ∧ ∀z,val j.1 z=0 ↔ z 1 - m*(z 0+t*z 1)-b*z 2=0 := by
  have l:= ((Form.one 1).minus (((Form.one 0).add ((Form.one 1).scale t)).scale m)).minus
    ((Form.one 2).scale b)
  apply unsplit j l ![-t,1,0] ![-t*b,b,1] ![1-t*m,m,0] _ s large
  · intro x hx
    have e:(fun i=>![-t*b,b,1] i+x*![1-t*m,m,0] i)=affine t x (m*x+b) := by
      ext i;fin_cases i <;> simp [affine] <;> ring
    rw [e];exact h x hx
  intro x
  refine ⟨x 2,x 0+t*x 1,?_⟩
  ext i;fin_cases i <;> simp [drop] <;> ring

theorem affine_live [Infinite K] (j:Eqn K XYZ plane D) (t:K) :
    ∃x y,val j (affine t x y)≠0 := by
  by_contra! h
  obtain ⟨z,hz⟩:=live j
  let a:Vec K:=![0,0,1]
  obtain ⟨s,_,hs⟩:=(Set.infinite_univ (α:=K)).exists_subset_card_eq (j.deg+1)
  have z0 (x:Vec K) (hx:x 2≠0) : val j x=0 := by
    have e:x=(fun i=>x 2*affine t ((x 0+t*x 1)/x 2) (x 1/x 2) i):=by
      ext i;fin_cases i <;> simp [affine] <;> field_simp; ring
    exact (congrArg (val j) e).trans (by rw [(form j).hom,h,mul_zero])
  by_cases he:z 2=0
  · have ha (r:K) (_:r∈s) : val j (fun i=>a i+r*z i)=0 :=
      z0 _ (by simp [a,he])
    exact hz (by simpa using (form j).everywhere a z s (by omega) ha 0 1)
  exact hz (z0 z he)


end
end CapTraceAtom101
#print axioms CapTraceAtom101.live
#print axioms CapTraceAtom101.unsplit
#print axioms CapTraceAtom101.directions
#print axioms CapTraceAtom101.line
#print axioms CapTraceAtom101.affine_live
