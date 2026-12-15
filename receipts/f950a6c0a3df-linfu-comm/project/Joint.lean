import Marks
namespace LF
open Classical
noncomputable section
variable (v : Params) {m n : Nat} {s e : W}
def scaled (x z b P Q : Rat) (k i : Nat) :=
  Q * (match i with | 0 => 0 | j+1 => zeroVal z b j k) +
    x * P * (if i=0 then z else oneVal z i k)

theorem kid_sum (mn : m<n) (hn : small n s) (h : inv (n::s) e)
    (f : Mark) (i : Nat) :
    total (kids m n e) (fun w => iw v (m::n::s) f w * flag (i+1) (w.count m)) =
    scaled v.x v.z (gate v.c n v.t) (iw v (n::s) f e) (iw v (n::s) (reset m n f) e)
      (e.count n - 1) i := by
  obtain ⟨e,rfl⟩ := inv_head hn h
  have g : ∀ j ∈ e, n ≤ j := fun j u => low hn j (h.1 (List.mem_cons_of_mem _ u))
  have p (a : Nat) (w : W) (ha : a=m ∨ a=n) (b : Nat) (hw : w ∈ fork m n b e) :
      iw v (m::n::s) f (m::a::w) * flag (i+1) ((m::a::w).count m) =
        if a=n then v.x * iw v (n::s) f (n::e) * bz m n v.z i (n::w)
        else iw v (n::s) (reset m n f) (n::e) * bz0 m n v.z (gate v.c n v.t) i (m::w) := by
    obtain ⟨gapw,u,_⟩ := (fork_mem mn g).mp hw
    have q : up n (a::w) = n::e := by
      change max n a :: up n w = _
      rw [u,Nat.max_eq_left (by omega)]
    rw [iw_rec v f mn hn gapw a ha,q,List.count_cons_self]
    have l (k : Nat) : flag (i+1) (k+1) = flag i k := by simp [flag]
    rw [l]
    rcases ha with t|t <;> subst a
    · simp only [if_neg (Nat.ne_of_lt mn),bz0,bz]; grind only
    · simp [bz]; grind
  rw [kids,total_map,fork,if_pos rfl,if_pos (by decide),total_app,total_map,total_map,
    scaled.eq_def,List.count_cons_self,Nat.add_sub_cancel]
  congr 1
  · have eq := total_congr (xs:=fork m n 0 e)
      (fun a h => p m a (Or.inl rfl) 0 h)
    simp only [if_neg (Nat.ne_of_lt mn),total_mul] at eq
    rw [eq]
    cases i with
    | zero => simp [bz0,bz,flag,Rat.mul_zero]
    | succ i =>
      have u (w : W) : bz0 m n v.z (gate v.c n v.t) (i+1) (m::w) =
          bz0 m n v.z (gate v.c n v.t) i w := by
        simp [bz0,bz_down v.z i w mn,Nat.ne_of_gt mn]
      simp only [u,zero_sum v.z _ mn g]
  · have eq := total_congr (xs:=fork m n 1 e)
      (fun a h => p n a (Or.inr rfl) 1 h)
    simp only [if_true,total_mul,one_head v.z mn g] at eq
    exact eq

theorem scaled_step (x z b P Q : Rat) (l k : Nat) (h : 0 < l) :
    scaled x z b P Q (l-1) (k+1) =
      x * (P * flag (k+2) l + z * (P * more (k+2) l)) +
      z * (Q * more (k+1) l) +
      (k:Rat) * (Q * flag (k+2) l + z * (Q * more (k+2) l)) + b * (Q * flag (k+1) l) := by
  simp only [scaled,zeroVal,oneVal,flag,more]; grind

theorem it_step (mn : m<n) (hs : good (n::s)) :
    Step v.x v.z (gate v.c n v.t) m n (it v n s) (it v m (n::s)) := by
  have hn : small n s := (List.pairwise_cons.mp hs).1
  intro f
  constructor
  · simp only [it,tally,ipool,total_flat,← total_mul]
    apply total_congr
    intro e he
    have h := ((ipool_ok hs).2 _).mp he
    rw [kid_sum v mn hn h f 0]
    obtain ⟨e,rfl⟩ := inv_head hn h
    simp [scaled,more]; grind
  · intro k
    simp only [it,tally,ipool,total_flat,← total_mul,← total_add]
    apply total_congr
    intro e he
    have h := ((ipool_ok hs).2 _).mp he
    rw [kid_sum v mn hn h f (k+1),scaled_step]
    obtain ⟨e,rfl⟩ := inv_head hn h
    simp

theorem joint (hs : good (m::s)) (pm : 0<m) : pt v (m::s) = it v m s := by
  induction s generalizing m with
  | nil =>
    apply rows_eq (pt_rows v hs) (it_rows v hs)
    intro f i
    simp [pt,it,tally,ipool,pool,gen,cuts,cross,wt,iw,hits,hi,legal,front,lmin,
      rmin,rmax,asc,absent,filled,pm]
  | cons n s ih =>
    obtain ⟨hm,h⟩ := List.pairwise_cons.mp hs
    obtain ⟨hn,u⟩ := List.pairwise_cons.mp h
    have mn := hm n List.mem_cons_self
    have a := pt_step v u hn hm pm
    rw [ih h (Nat.lt_trans pm mn)] at a
    have b := it_step v mn h
    apply rows_eq (pt_rows v hs) (it_rows v hs)
    intro f i
    cases i with
    | zero => rw [(a f).1,(b f).1]
    | succ i => rw [(a f).2,(b f).2]
end
end LF
