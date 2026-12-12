import Hobbs.R2.GOrient

/-! Every actual two-cut step is an ordered expansion after any
relabelling of the old table. The two rows in that old table are chosen
before the relabelling, and the new ear is always matched to itself. -/

namespace Hobbs.MiddleGraph
namespace Reindex

variable {T V W B : Table} {k a b i j x y l d e : Nat}

/-- Rows before adjoining the last ear. -/
def pieces (W : Table) (k i j l d : Nat) : Table :=
  cutAt (cutAt W k i l) (k+1) (j+1) (if i = j then d-l else d)

theorem pieces_num (h : Numbered W k) (hi : i < W.length) (hj : j < W.length)
    (l d : Nat) : Numbered (pieces W k i j l d) (k+2) := by
  exact cut_num (cut_num h hi _) (by rw [cut_length _ _ _ hi]; omega) _

theorem pieces_diff (hi : i < W.length) (hj : j < W.length) (h : i < j)
    (k l d : Nat) :
    (atR W i :: atR W j :: pieces W k i j l d).Perm
      (cutRow k l (atR W i) ++ cutRow (k+1) d (atR W j) ++ W) := by
  have bound : j+1 < (cutAt W k i l).length := by rw [cut_length _ _ _ hi]; omega
  have p := perm_both (perm_cut W k l hi) (perm_cut _ (k+1) d bound)
  rw [cut_after hi h] at p
  rwa [pieces,if_neg (Nat.ne_of_lt h)]

theorem pieces_same (hi : i < W.length) (h : l < d) (k : Nat) :
    (atR W i :: pieces W k i i l d).Perm (tri k (k+1) l d (atR W i) ++ W) := by
  have bound : i+1 < (cutAt W k i l).length := by rw [cut_length _ _ _ hi]; omega
  have p := perm_both (perm_cut W k l hi) (perm_cut _ (k+1) (d-l) bound)
  rw [(cut_two hi k l).2] at p
  have q := (List.Perm.swap ..).trans p
  have r := q.trans (List.Perm.swap ..)
  simpa [pieces,tri,cutRow,atR,weightAt,Nat.sub_sub,show l+(d-l) = d by omega]
    using r.cons_inv

theorem graft (r : Relabel W T k) (hi : i < W.length) (hj : j < W.length)
    (p : Pair k a b) (e : Nat)
    (matchRows : ((pieces W k i j l d).map (norm (ext r.vert k a b))).Perm
      (B.map (norm id))) :
    ∃ s : Relabel (expand W k i j l d e) (B ++ [(k,k+1,e)]) (k+2),
      s.edge ((expand W k i j l d e).length-1) = (B ++ [(k,k+1,e)]).length-1 :=
  pair_last (ext_perm r.vperm p) (pieces_num r.numbered hi hj l d) matchRows
    (P := (k,k+1,e)) (Q := (k,k+1,e)) (by change k < k+2; omega)
    (by change k+1 < k+2; omega) (ext_last r.vert p e)

theorem aligned (r : Relabel W T k) (hi : i < W.length) (hj : j < W.length) (ord : i ≤ j)
    (eqi : r.edge i = x) (eqj : r.edge j = y) (g : Shape T B k x y)
    (pos : 1 ≤ e) (small : e ≤ 19) :
    ∃ l d, GoodExpand W k i j l d e ∧
      ∃ s : Relabel (expand W k i j l d e) (B ++ [(k,k+1,e)]) (k+2),
        s.edge ((expand W k i j l d e).length-1) = (B ++ [(k,k+1,e)]).length-1 := by
  cases g with
  | @different _ a b L D ne pair hL hD p =>
    subst x y
    have lt : i < j := Nat.lt_of_le_of_ne ord (fun h => ne (congrArg r.edge h))
    obtain ⟨l,hl,pl⟩ := orient (match_old r hi a b) hL (fresh r.vert k a b)
    obtain ⟨d,hd,pd⟩ := orient (match_old r hj a b) hD (fresh' r.vert k a b)
    refine ⟨l,d,⟨⟨ord,hj,hl.1,hl.2,hd.1,hd.2,by omega⟩,pos,small⟩,?_⟩
    apply graft r hi hj pair
    have p1 := (pieces_diff hi hj lt k l d).map (norm (ext r.vert k a b))
    have p2 := p.map (norm id)
    simp only [List.map_cons,List.map_append,match_old r hi,match_old r hj] at p1 p2
    have pt := perm_norm r (f := ext r.vert k a b) (fun _ h => old _ _ _ h)
    exact (p1.trans (((pl.append pd).append pt).trans p2.symm)).cons_inv.cons_inv
  | @together a b L D pair ok p =>
    have ij : i = j := r.edge_inj hi hj (eqi.trans eqj.symm)
    subst j x
    obtain ⟨c,z,l,d,q,h,m⟩ := orient_three r hi pair ok
    refine ⟨l,d,⟨⟨ord,hj,h.1,by omega,by omega,h.2.2,fun _ => h.2.1⟩,pos,small⟩,?_⟩
    apply graft r hi hj q
    have p1 := (pieces_same hi h.2.1 k).map (norm (ext r.vert k c z))
    have p2 := p.map (norm id)
    simp only [List.map_cons,List.map_append,match_old r hi] at p1 p2
    have pt := perm_norm r (f := ext r.vert k c z) (fun _ h' => old _ _ _ h')
    exact (p1.trans ((m.append pt).trans p2.symm)).cons_inv

end Reindex

theorem AddEar.expand_ear {T V : Table} {k : Nat} (h : AddEar T V k) :
    ∃ x y, x < T.length ∧ y < T.length ∧ ∀ {W : Table} (r : Relabel W T k),
       ∃ i j l d e, GoodExpand W k i j l d e ∧
       ((r.edge i = x ∧ r.edge j = y) ∨ (r.edge i = y ∧ r.edge j = x)) ∧
       ∃ s : Relabel (expand W k i j l d e) V (k+2),
             s.edge ((expand W k i j l d e).length-1) = V.length-1 := by
  obtain ⟨A,B,e,c,f,pos,small,rfl⟩ := h
  obtain ⟨x,y,hx,hy,g⟩ := Reindex.shape c f
  refine ⟨x,y,hx,hy,?_⟩
  intro W r
  obtain ⟨i,hi,eqi⟩ := Renaming.onto r.eperm hx
  obtain ⟨j,hj,eqj⟩ := Renaming.onto r.eperm hy
  by_cases ord : i ≤ j
  · obtain ⟨l,d,sites,s⟩ := Reindex.aligned r hi hj ord eqi eqj g pos small
    exact ⟨i,j,l,d,e,sites,.inl ⟨eqi,eqj⟩,s⟩
  · obtain ⟨l,d,sites,s⟩ := Reindex.aligned r hj hi (by omega) eqj eqi g.swap pos small
    exact ⟨j,i,l,d,e,sites,.inr ⟨eqj,eqi⟩,s⟩

end Hobbs.MiddleGraph

