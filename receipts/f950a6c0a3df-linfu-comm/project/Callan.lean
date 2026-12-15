import LinFu
import Move
namespace LF
variable (v : Params) {s : W} {m n : Nat}
theorem ht_step (h : good (n::s)) (pn : 0<n) (m : Nat) :
    Step v.x v.z (gate v.c n v.t) m n (ht v (n::s)) (ht v (m::n::s)) := by
  intro f
  constructor
  · simp only [ht,tally,histories,total_flat,← total_mul]
    apply total_congr
    intro w hw
    obtain ⟨p,_,u⟩ := (history_ok h).2 w hw
    change total _ (fun y => takeVal v f 0 (record (m::n::s) y)) = _
    rw [block_sum,leaf_weight v m n f _ pn u,if_pos p]
    simp [wraps,record,wrap_weight v m n f _ 0 1 (by decide),more,p,flag,
      show 0≠(record (n::s) w).a.k by omega]; grind
  · intro i
    simp only [ht,tally,histories,total_flat,← total_mul,← total_add]
    apply total_congr
    intro w hw
    have u := ((history_ok h).2 w hw).2.2
    change total _ (fun y => takeVal v f (i+1) (record (m::n::s) y)) = _
    rw [block_sum,leaf_weight v m n f _ pn u,wraps_total]
    unfold flag more
    grind

theorem ht_rows (hs : good (m::s)) : Rows v.z (m::s).length (ht v (m::s)) :=
  tally_rows (fun w h => ((history_ok hs).2 w h).2.1)

theorem ht_eq (hs : good (m::s)) (pm : 0<m) (hc : v.c ≤ hi (m::s)) :
    ht v (m::s) = it v m s := by
  induction s generalizing m with
  | nil =>
    apply rows_eq (ht_rows v hs) (it_rows v hs)
    intro f i
    simp [hi] at hc
    simp [hc,ht,it,tally,histories,record,seed,stake,ipool,iw,hits,hi,rmin,absent,filled]
    -- For a singleton the initial u value equals the cap.
  | cons n s ih =>
    obtain ⟨hm,h⟩ := List.pairwise_cons.mp hs
    have mn := hm n List.mem_cons_self
    have a := ht_step v h (Nat.lt_trans pm mn) m
    have e : v.c ≤ hi (n::s) := by simp only [hi] at hc ⊢; omega
    rw [ih h (Nat.lt_trans pm mn) e] at a
    have b := it_step v mn h
    apply rows_eq (ht_rows v hs) (it_rows v hs)
    intro f i
    cases i with
    | zero => rw [(a f).1,(b f).1]
    | succ i => rw [(a f).2,(b f).2]
theorem history_cap (hs : good (m::s)) (w : W) :
    (record (m::s) w).u ≤ hi (m::s) := by
  induction s generalizing m w with
  | nil => simp [record,seed,hi]
  | cons n s ih =>
    have u := ih (List.pairwise_cons.mp hs).2
    match w with
    | [] | [_] => simp [record,seed,hi]; omega
    | i::j::w =>
      have := u w
      simp only [record,move,hi] at this ⊢
      split <;> simp only <;> omega

theorem history_joint (hs : good (m::s)) (pm : 0<m) :
    jointAt (histories (m::s)) (ipool (m::s)) (record (m::s)) (I (m::s)) := by
  intro x z t nz c k f
  let v : Params := ⟨t,z,nz,x,c⟩
  have ps : pos (m::s) := fun i h => Nat.lt_of_lt_of_le pm
    (low (List.pairwise_cons.mp hs).1 _ h)
  by_cases hc : c ≤ hi (m::s)
  · cases k with
    | zero =>
      have a (w : W) (h : w ∈ histories (m::s)) :
          val x z t c 0 f (record (m::s) w) = 0 := by
        have := ((history_ok hs).2 w h).1
        simp [val,flag,show 0≠(record (m::s) w).a.k by omega,Rat.mul_zero]
      have b (w : W) (h : w ∈ ipool (m::s)) : val x z t c 0 f (I (m::s) w) = 0 := by
        obtain ⟨w,rfl⟩ := inv_head (List.pairwise_cons.mp hs).1 (((ipool_ok hs).2 _).mp h)
        simp [val,I,flag,Rat.mul_zero]
      exact (total_congr a).trans (by rw [total_congr b,total_zero,total_zero])
    | succ k =>
      change (ht v (m::s)).q f k = _
      rw [ht_eq v hs pm hc]
      apply total_congr
      intro w _
      simp only [I,val,iw,v,mex_iff ps,hc,true_and,List.headD_cons]
      have := mex_iff ps c w; grind
  · have a (w : W) : val x z t c k f (record (m::s) w) = 0 := by
      simp [val,if_neg (fun h => hc (Nat.le_trans h (history_cap hs w))),Rat.zero_mul]
    have b (w : W) : val x z t c k f (I (m::s) w) = 0 := by
      simp [val,I,if_neg (fun h => hc (Nat.le_trans h (mex_le _ w))),Rat.zero_mul]
    simp only [a,b,total_zero]

theorem callan_histories (d : Nat) (a : Six) :
    let l := alphabet (d+1)
    (fiber (histories l) (record l) a).length =
    (fiber (permutations (d+1)) (piScore (d+1)) a).length := by
  have hs := alpha_good (d+1)
  have ps := alpha_pos (d+1)
  have len : (alphabet (d+1)).length = d+1 := by simp [alphabet,enc]
  unfold permutations piScore
  cases e : alphabet (d+1) with
  | nil => simp [e] at len
  | cons m s =>
    rw [e] at hs ps
    have pm := ps m List.mem_cons_self
    exact (six_eq (history_joint hs pm) a).trans (six_eq (concrete hs pm) a).symm
end LF
