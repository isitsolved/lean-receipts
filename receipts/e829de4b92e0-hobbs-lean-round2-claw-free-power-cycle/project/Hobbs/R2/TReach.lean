import Hobbs.R2.TCovers
import Hobbs.R2.GExpand

namespace Hobbs.MiddleGraph

theorem Recognized.step {U V : Table} {k : Nat} (h : Recognized k U)
    (ear : AddEar U V k) (valid : ValidCycles V) (new : NewShort V) :
    Recognized (k+2) V := by
  obtain ⟨D,mem,num,T,fit,⟨r⟩⟩ := h
  obtain ⟨x,y,hx,hy,g⟩ := ear.expand_ear
  obtain ⟨a,ha,ea⟩ := Renaming.onto r.eperm hx
  obtain ⟨b,hb,eb⟩ := Renaming.onto r.eperm hy
  have len : D.rows.length = T.length := by rw [← fit.shape,erase_length]
  obtain ⟨i,j,s,act,ij,bj,pair,ok⟩ := all_covers mem num a b (by omega) (by omega)
  obtain ⟨W,fit',w,he⟩ := s.preserving ok fit
  let f := w.trans r
  have p : (f.edge i = x ∧ f.edge j = y) ∨ (f.edge i = y ∧ f.edge j = x) := by
    change (r.edge (w.edge i) = x ∧ r.edge (w.edge j) = y) ∨ _
    rw [he]
    rcases pair with ⟨m,n⟩|⟨m,n⟩
    · exact .inl ⟨by rw [m,ea],by rw [n,eb]⟩
    · right
      change r.edge (w.edge i) = y ∧ r.edge (w.edge j) = x
      rw [he,m,n,ea,eb]
      exact ⟨rfl,rfl⟩
  obtain ⟨u,v,l,d,e,sites,p',q,fix⟩ := g f
  have uv := sites.1.1
  have bv := sites.1.2.1
  have bu : u < W.length := by omega
  have bi : i < W.length := by rw [w.len]; omega
  have bj' : j < W.length := by rw [w.len]; omega
  have alt : (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
    rcases p with ⟨m,n⟩|⟨m,n⟩ <;> rcases p' with ⟨o,t⟩|⟨o,t⟩
    · exact .inl ⟨f.edge_inj bu bi (o.trans m.symm),f.edge_inj bv bj' (t.trans n.symm)⟩
    · exact .inr ⟨f.edge_inj bu bj' (o.trans n.symm),f.edge_inj bv bi (t.trans m.symm)⟩
    · exact .inr ⟨f.edge_inj bu bj' (o.trans n.symm),f.edge_inj bv bi (t.trans m.symm)⟩
    · exact .inl ⟨f.edge_inj bu bi (o.trans m.symm),f.edge_inj bv bj' (t.trans n.symm)⟩
  have eu : u = i := by omega
  have ev : v = j := by omega
  subst u v
  have rev : q.inverse.edge (V.length-1) = (expand W k i j l d e).length-1 := by
    rw [← fix]
    apply q.restores
    rw [expand_length sites]
    omega
  obtain ⟨F,m,n,Z,hZ,⟨z⟩⟩ := act fit' sites (q.inverse.valid valid) (q.inverse.new_short rev new)
  exact ⟨F,m,n,Z,hZ,⟨z.trans q⟩⟩

private def other : Pattern := ⟨d00.rows,d00.family,[[0,1],[1,2]]⟩

theorem Recognized.base {a b c : Nat} (pa : 1 ≤ a) (pb : 1 ≤ b) (pc : 1 ≤ c)
    (ab : a+b ≤ 20) (valid : ValidCycles (theta a b c))
    (short : NewShort (theta a b c)) : Recognized 2 (theta a b c) := by
  have pos : Positive (theta a b c) := by
    intro i h
    change i < 3 at h
    have alt : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases alt with rfl|rfl|rfl
    · exact pa
    · exact pb
    · exact pc
  have m : a+c ≤ 20 ∨ b+c ≤ 20 := by
    obtain ⟨I,h,hd,low⟩ := short
    have check : Search.covers (erase (theta a b c)) [[0,2],[1,2]] = true := by
      change Search.covers d00.rows [[0,2],[1,2]] = true
      decide +kernel
    obtain ⟨q,m,perm⟩ := Search.covers_sound check ((erase_circuit ..).mpr h)
      (by rw [erase_length]; exact hd)
    rw [mass_perm _ perm] at low
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact .inl (by simpa [massAt,weightAt,theta] using low)
    · exact .inr (by simpa [massAt,weightAt,theta] using low)
  have go (D F : Pattern) (mem : D ∈ patterns) (cnt : 2*D.rows.length = 3*2)
      (s : Change) (ok : s.respects 2 D F = true) (fit : Fits F (theta a b c)) :
      Recognized 2 (theta a b c) := by
    obtain ⟨U,h,r,_⟩ := s.preserving ok fit
    exact ⟨D,mem,cnt,U,h,⟨r⟩⟩
  by_cases ac : a+c ≤ 20
  · by_cases bc : b+c ≤ 20
    · refine go d01 d01 (by simp [patterns]) rfl ⟨[0,1],[0,1,2]⟩ (by decide +kernel)
        ⟨rfl,valid,pos,?_⟩
      intro q h
      simp only [d01,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> simp [d01,massAt,weightAt,theta,ab,ac,bc]
    · refine go d00 d00 (by simp [patterns]) rfl ⟨[0,1],[0,1,2]⟩ (by decide +kernel)
        ⟨rfl,valid,pos,?_⟩
      intro q h
      simp only [d00,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> simp [d00,massAt,weightAt,theta,ab,ac,bc]
  · have bc := m.resolve_left ac
    refine go d00 other (by simp [patterns]) rfl ⟨[0,1],[1,0,2]⟩ (by decide +kernel)
      ⟨rfl,valid,pos,?_⟩
    intro q h
    simp only [other,d00,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> simp [other,d00,massAt,weightAt,theta,ab,ac,bc]

end Hobbs.MiddleGraph
