import SmallScan
import StandardGraph
namespace Prizmic.Small

set_option maxHeartbeats 4000000 in
theorem covered {n m r s R : ℕ}
    (h : (EvenRange n m r s ∧ R=r) ∨ (OddRange n m r s ∧ R=r+1))
    (hs : R < 10) : ∃ t ∈ table, t.R=R ∧ t.n=n ∧ t.m=m := by
  have he : R=6 ∨ R=8 := by unfold EvenRange OddRange at h; omega
  rcases h with ⟨hh,hR⟩|⟨hh,hR⟩
  · unfold EvenRange at hh
    rcases he with h'|h'
    · have hr : r=6 := by omega
      subst R; subst r
      have hS : s=2 ∨ s=4 ∨ s=6 := by omega
      rcases hS with rfl|rfl|rfl
      · have hN : n=14 ∨ n=18 := by omega
        rcases hN with rfl|rfl
        · exact ⟨⟨6,14,43,0,0,0,0,0⟩,by decide,rfl,rfl,by change 43=m; omega⟩
        · exact ⟨⟨6,18,55,0,0,0,0,0⟩,by decide,rfl,rfl,by change 55=m; omega⟩
      · have hN : n=16 ∨ n=20 := by omega
        rcases hN with rfl|rfl
        · exact ⟨⟨6,16,50,0,0,0,0,0⟩,by decide,rfl,rfl,by change 50=m; omega⟩
        · exact ⟨⟨6,20,62,5,6,9,5,1⟩,by decide,rfl,rfl,by change 62=m; omega⟩
      · have hN : n=18 ∨ n=22 := by omega
        rcases hN with rfl|rfl
        · exact ⟨⟨6,18,57,0,0,0,0,0⟩,by decide,rfl,rfl,by change 57=m; omega⟩
        · exact ⟨⟨6,22,69,5,6,11,5,1⟩,by decide,rfl,rfl,by change 69=m; omega⟩
    · have hr : r=8 := by omega
      subst R; subst r
      have hS : s=2 ∨ s=4 ∨ s=6 ∨ s=8 := by omega
      rcases hS with rfl|rfl|rfl|rfl
      · have hN : n=18 ∨ n=22 ∨ n=26 := by omega
        rcases hN with rfl|rfl|rfl
        · exact ⟨⟨8,18,73,0,0,0,0,0⟩,by decide,rfl,rfl,by change 73=m; omega⟩
        · exact ⟨⟨8,22,89,0,0,0,0,0⟩,by decide,rfl,rfl,by change 89=m; omega⟩
        · exact ⟨⟨8,26,105,8,8,10,2,6⟩,by decide,rfl,rfl,by change 105=m; omega⟩
      · have hN : n=20 ∨ n=24 ∨ n=28 := by omega
        rcases hN with rfl|rfl|rfl
        · exact ⟨⟨8,20,82,0,0,0,0,0⟩,by decide,rfl,rfl,by change 82=m; omega⟩
        · exact ⟨⟨8,24,98,0,0,0,0,0⟩,by decide,rfl,rfl,by change 98=m; omega⟩
        · exact ⟨⟨8,28,114,8,8,12,2,6⟩,by decide,rfl,rfl,by change 114=m; omega⟩
      · have hN : n=22 ∨ n=26 ∨ n=30 := by omega
        rcases hN with rfl|rfl|rfl
        · exact ⟨⟨8,22,91,0,0,0,0,0⟩,by decide,rfl,rfl,by change 91=m; omega⟩
        · exact ⟨⟨8,26,107,0,0,0,0,0⟩,by decide,rfl,rfl,by change 107=m; omega⟩
        · exact ⟨⟨8,30,123,8,8,14,2,6⟩,by decide,rfl,rfl,by change 123=m; omega⟩
      · have hN : n=24 ∨ n=28 ∨ n=32 := by omega
        rcases hN with rfl|rfl|rfl
        · exact ⟨⟨8,24,100,0,0,0,0,0⟩,by decide,rfl,rfl,by change 100=m; omega⟩
        · exact ⟨⟨8,28,116,0,0,0,0,0⟩,by decide,rfl,rfl,by change 116=m; omega⟩
        · exact ⟨⟨8,32,132,8,8,16,2,6⟩,by decide,rfl,rfl,by change 132=m; omega⟩
  · unfold OddRange at hh
    rcases he with h'|h'
    · have hr : r=5 := by omega
      subst R; subst r
      have hS : s=16 ∨ s=20 := by omega
      rcases hS with rfl|rfl
      · have hN : n=18 ∨ n=20 := by omega
        rcases hN with rfl|rfl
        · exact ⟨⟨6,18,53,0,0,0,0,0⟩,by decide,rfl,rfl,by change 53=m; omega⟩
        · exact ⟨⟨6,20,58,0,0,0,0,0⟩,by decide,rfl,rfl,by change 58=m; omega⟩
      · have hN : n=22 ∨ n=24 := by omega
        rcases hN with rfl|rfl
        · exact ⟨⟨6,22,65,9,6,7,1,7⟩,by decide,rfl,rfl,by change 65=m; omega⟩
        · exact ⟨⟨6,24,70,11,6,7,1,7⟩,by decide,rfl,rfl,by change 70=m; omega⟩
    · have hr : r=7 := by omega
      subst R; subst r
      have hS : s=20 ∨ s=24 ∨ s=28 := by omega
      rcases hS with rfl|rfl|rfl
      · have hN : n=22 ∨ n=24 ∨ n=26 := by omega
        rcases hN with rfl|rfl|rfl
        · exact ⟨⟨8,22,87,0,0,0,0,0⟩,by decide,rfl,rfl,by change 87=m; omega⟩
        · exact ⟨⟨8,24,94,0,0,0,0,0⟩,by decide,rfl,rfl,by change 94=m; omega⟩
        · exact ⟨⟨8,26,101,0,0,0,0,0⟩,by decide,rfl,rfl,by change 101=m; omega⟩
      · have hN : n=26 ∨ n=28 ∨ n=30 := by omega
        rcases hN with rfl|rfl|rfl
        · exact ⟨⟨8,26,103,0,0,0,0,0⟩,by decide,rfl,rfl,by change 103=m; omega⟩
        · exact ⟨⟨8,28,110,0,0,0,0,0⟩,by decide,rfl,rfl,by change 110=m; omega⟩
        · exact ⟨⟨8,30,117,0,0,0,0,0⟩,by decide,rfl,rfl,by change 117=m; omega⟩
      · have hN : n=30 ∨ n=32 ∨ n=34 := by omega
        rcases hN with rfl|rfl|rfl
        · exact ⟨⟨8,30,119,12,8,10,2,6⟩,by decide,rfl,rfl,by change 119=m; omega⟩
        · exact ⟨⟨8,32,126,14,8,10,2,6⟩,by decide,rfl,rfl,by change 126=m; omega⟩
        · exact ⟨⟨8,34,133,16,8,10,2,6⟩,by decide,rfl,rfl,by change 133=m; omega⟩

theorem spec_facts {t : Spec} (h : t ∈ table) :
    2 ≤ t.n ∧ t.n ≤ 34 ∧ 6 ≤ t.R ∧ t.R+1 ≤ t.n ∧ (t.R=6 ∨ t.R=8) ∧
    (t.M=0 ∨ (t.R=6 ∧ t.a=5 ∧ t.b=1) ∨ (t.R=6 ∧ t.a=1 ∧ t.b=7) ∨
      (t.R=8 ∧ t.a=2 ∧ t.b=6)) := by
  simp only [table,List.mem_cons,List.not_mem_nil] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h <;> first | contradiction | decide

theorem exceptional_exists {t : Spec} (h : t ∈ table) (hm : t.M ≠ 0) :
    ∃ E, Example t.n t.m t.R t.a t.b E := by
  simp only [table,List.mem_cons,List.not_mem_nil] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact False.elim (hm rfl)
  · exact False.elim (hm rfl)
  · exact False.elim (hm rfl)
  · exact ⟨g20_62,g20_62_result.2⟩
  · exact False.elim (hm rfl)
  · exact ⟨g22_69,g22_69_result.2⟩
  · exact False.elim (hm rfl)
  · exact ⟨g22_65,g22_65_result.2⟩
  · exact False.elim (hm rfl)
  · exact ⟨g24_70,g24_70_result.2⟩
  · exact False.elim (hm rfl)
  · exact False.elim (hm rfl)
  · exact ⟨g26_105,g26_105_result.2⟩
  · exact False.elim (hm rfl)
  · exact False.elim (hm rfl)
  · exact ⟨g28_114,g28_114_result.2⟩
  · exact False.elim (hm rfl)
  · exact False.elim (hm rfl)
  · exact ⟨g30_123,g30_123_result.2⟩
  · exact False.elim (hm rfl)
  · exact False.elim (hm rfl)
  · exact ⟨g32_132,g32_132_result.2⟩
  · exact False.elim (hm rfl)
  · exact False.elim (hm rfl)
  · exact ⟨g30_119,g30_119_result.2⟩
  · exact False.elim (hm rfl)
  · exact False.elim (hm rfl)
  · exact ⟨g32_126,g32_126_result.2⟩
  · exact False.elim (hm rfl)
  · exact False.elim (hm rfl)
  · exact ⟨g34_133,g34_133_result.2⟩
  · contradiction

end Prizmic.Small

#print axioms Prizmic.Small.covered
#print axioms Prizmic.Small.exceptional_exists

