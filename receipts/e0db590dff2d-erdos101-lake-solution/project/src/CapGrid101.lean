import CapGridPaths101
namespace CapGrid101
open Filter Classical
noncomputable section

open Finset CapGridBins101 CapGridCount101 CapGridData101 CapGridTrim101 CapGridPaths101
variable {ι:Type} {E G:Finset ι} {n m D J L:ℕ}
  {X Z P a:ι→ℝ} {Y:ℝ→ℝ}

theorem valid (hg:G⊆E) {r:ι×ι} (h:r∈paths G Z) : CapGridData101.Path E Z r := by
  obtain ⟨a,b,c,d⟩ := in_paths.mp h
  exact ⟨hg a,hg b,c,d⟩

theorem build (h:Input D J n E X Z P a Y) (hm:0<m) (hg:G⊆E) {K:ℕ}
    (den:n^3≤K*(rich (paths G Z) (code E X Z P m) L).card) :
    ∃ R U V B, Output L m K n E X Z P R U V B := by
  let S := paths G Z
  let k := code E X Z P m
  let R := rich S k L
  obtain ⟨B,hB⟩ := choose_paths S k L
  have base (r) (hr:r∈R) : CapGridData101.Path E Z r :=
    valid hg (mem_filter.mp hr).1
  have hit (r) (hr:r∈R) (i) : CapGridData101.Path E Z (B r i) :=
    valid hg ((hB r hr).2 i).1
  have pivot (r) (hr:r∈R) (i) : P (B r i).1=P r.1 ∧ P (B r i).2=P r.2 := by
    have eq := ((hB r hr).2 i).2
    exact ⟨congrArg (fun t => t.1.1) eq,congrArg (fun t => t.1.2.1) eq⟩
  refine ⟨R,link (E.image X) m,link (E.image Z) m,B,
    den,link_size _ hm,link_size _ hm,symmetric,symmetric,base,hit,pivot,?_,?_⟩
  · intro r hr i
    have eq := ((hB r hr).2 i).2
    obtain ⟨a,b,_⟩ := base r hr
    obtain ⟨c,d,_⟩ := hit r hr i
    exact ⟨linked.mpr ⟨mem_image_of_mem X a,mem_image_of_mem X c,congrArg (fun t => t.2.1) eq⟩,
      linked.mpr ⟨mem_image_of_mem X b,mem_image_of_mem X d,congrArg (fun t => t.2.2) eq⟩,
      linked.mpr ⟨mem_image_of_mem Z a,mem_image_of_mem Z c,congrArg (fun t => t.1.2.2) eq⟩⟩
  intro r hr i j hz
  obtain ⟨a,b,_,zi⟩ := hit r hr i
  obtain ⟨c,d,_,zj⟩ := hit r hr j
  apply (hB r hr).1
  exact Prod.ext
    (h.zp a c (Prod.ext hz ((pivot r hr i).1.trans (pivot r hr j).1.symm)))
    (h.zp b d (Prod.ext (zi.symm.trans (hz.trans zj)) ((pivot r hr i).2.trans (pivot r hr j).2.symm)))

theorem grid (D J L:ℕ) (hJ:0<J) : Grid D J L := by
  let m := len D J L
  have hm:0<m := by unfold m len;omega
  refine ⟨m,16*J^2,m+8*J^2,hm,by positivity,by omega,?_⟩
  intro ι n E X Z P a Y hn h
  obtain ⟨G,f,hg,den,hf,hs⟩ := steer h hJ hm (by omega)
  exact build h hm hg (density h hJ hg den (by omega) hf hs rfl (by omega))


end
end CapGrid101
#print axioms CapGrid101.valid
#print axioms CapGrid101.build
#print axioms CapGrid101.grid
