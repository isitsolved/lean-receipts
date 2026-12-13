import CapChordPaths101

namespace CapChordGrid101
open CapChordData101 CapAnnulusAxis101 CapProbe101 CapBandPoly101
open CapGridCount101 (group in_group size)
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {ι α β:Type} {E F G:Finset ι} {n m D J L p K:ℕ} {X Z P a:ι→ℂ} {Y:ℂ→ℂ}

open CapGridPaths101 (rich choose_paths)
variable {u v:Axis D m n} {w:ℂ→Axis D m n}

theorem valid (hg:G⊆E) {r:ι×ι} (h:r∈paths G Z) : CapChordGrid101.Path E Z r := by
  obtain ⟨a,b,c,d⟩ := in_paths.mp h
  exact ⟨hg a,hg b,c,d⟩

theorem build (h:Input D J n E X Z P a Y) (hh:Panels G X Z P a u v w) (hg:G⊆E) {K:ℕ}
    (den:n^3≤K*(rich (paths G Z) (code X Z P u v) L).card) :
    ∃ R U V B, Output L m K n E X Z P R U V B := by
  let S := paths G Z
  let k := code X Z P u v
  let R := rich S k L
  obtain ⟨B,hB⟩ := choose_paths S k L
  have base (r) (hr:r∈R) : CapChordGrid101.Path E Z r :=
    valid hg (mem_filter.mp hr).1
  have hit (r) (hr:r∈R) (i) : CapChordGrid101.Path E Z (B r i) :=
    valid hg ((hB r hr).2 i).1
  have pivot (r) (hr:r∈R) (i) : P (B r i).1=P r.1 ∧ P (B r i).2=P r.2 := by
    have eq := ((hB r hr).2 i).2
    exact ⟨congrArg (fun t => t.1.1) eq,congrArg (fun t => t.1.2.1) eq⟩
  refine ⟨R,u.link,v.link,B,
    den,u.size,v.size,u.sym,v.sym,base,hit,pivot,?_,?_⟩
  · intro r hr i
    have eq := ((hB r hr).2 i).2
    obtain ⟨a,b,_⟩ := in_paths.mp (show r∈paths G Z from (mem_filter.mp hr).1)
    obtain ⟨c,d,_⟩ := in_paths.mp ((hB r hr).2 i).1
    exact ⟨u.linked.mpr ⟨hh.x _ a,hh.x _ c,congrArg (fun t => t.2.1) eq⟩,
      u.linked.mpr ⟨hh.x _ b,hh.x _ d,congrArg (fun t => t.2.2) eq⟩,
      v.linked.mpr ⟨hh.z _ a,hh.z _ c,congrArg (fun t => t.1.2.2) eq⟩⟩
  intro r hr i j hz
  obtain ⟨a,b,_,zi⟩ := hit r hr i
  obtain ⟨c,d,_,zj⟩ := hit r hr j
  apply (hB r hr).1
  exact Prod.ext
    (h.zp a c (Prod.ext hz ((pivot r hr i).1.trans (pivot r hr j).1.symm)))
    (h.zp b d (Prod.ext (zi.symm.trans (hz.trans zj)) ((pivot r hr i).2.trans (pivot r hr j).2.symm)))


theorem grid (D J L:ℕ) (hJ:0<J) : Grid D J L := by
  obtain ⟨p,hp,adm⟩:=axes D
  let q:=fee J p
  have hq:0<q:=by unfold q fee CapAnnulusSelect101.selectJ;positivity
  let m:=len D q L
  have hm:0<m:=by unfold m len;omega
  refine ⟨m,16*q^2,m+8*q^2+reserve J p m,hm,by positivity,by omega,?_⟩
  intro ι n E X Z P a Y hn h
  obtain ⟨F,hF,h',u,v,w,hh⟩:=purchase adm hp h hJ hm (by omega)
  obtain ⟨G,f,hg,den,hf,hs⟩:=steer h' hh hq hm (by omega)
  have hh':Panels G X Z P a u v w:=
    ⟨fun i hi=>hh.x i (hg hi),fun i hi=>hh.z i (hg hi),fun i hi=>hh.b i (hg hi)⟩
  exact build h hh' (fun _ hi=>hF (hg hi)) (density h' hh hq hg den (by omega) hf hs rfl (by omega))
end
end CapChordGrid101
#print axioms CapChordGrid101.build
#print axioms CapChordGrid101.grid
