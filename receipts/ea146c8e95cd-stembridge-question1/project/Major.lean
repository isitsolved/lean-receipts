import Decor
namespace Orbit
noncomputable section
set_option linter.unusedVariables false
set_option maxHeartbeats 600000
variable {n m i j : Nat}
def moment : Int → List Int → Int
 | _,[] => 0
 | d,x::xs => d*x + moment (d+1) xs
theorem moment_app (d : Int) (l t : List Int) :
    moment d (l++t)=moment d l + moment (d+l.length) t := by
  induction l generalizing d with
  | nil => simp [moment]
  | cons x l ih =>
    rw [List.cons_append,moment,moment,ih,List.length_cons,Int.natCast_add,Int.natCast_one,
      show d+1+l.length=d+(l.length+1:Int) by omega]
    omega
theorem moment_zeros (d : Int) (k : Nat) : moment d (List.replicate k 0)=0 := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,moment,ih]
theorem blockLen (a p q g : Nat) : (blockD a p q g).length=g+1 := by
  cases g <;> simp [blockD]
def flag (a x : Nat) : Int := if x<a then 1 else 0
def high (a x : Nat) : Int := if x<a then 0 else 1
theorem blockCost (d : Int) (a x y b u v g : Nat) (i j : Int)
    (left : high a x + i=high b u)
    (right : e y a=e v b+j)
    (join : d=0 ∨ e y x + i=e v u + j) :
    moment d (blockD a x y g) + d*i=moment d (blockD b u v g) + (d+g)*j := by
  cases g with
  | zero =>
    rcases join with rfl|a
    · simp [blockD,moment]
    · simp only [blockD,moment,Int.add_zero,Int.natCast_zero,← Int.mul_add,a]
  | succ g =>
    simp only [blockD,moment,moment_app,moment_zeros,List.length_replicate,
      Int.natCast_add,Int.natCast_one,Int.add_zero,Int.zero_add]
    change d*high a x + (d+1+g)*e y a + _ = d*high b u + (d+1+g)*e v b + _
    rw [right,Int.mul_add,← left,Int.mul_add,show d+1+g=d+(g+1:Int) by omega]
    omega
def entries (p : Perm (board n)) := (List.range n).map (fun i => p.f i+1)
def rawDes (x : Decor n m) := profile 1 0 (2*n+2) (entries x.1) x.2.val

theorem telescope (p : Perm (board n)) (g : Ns) (len : g.length=n+1) :
    moment 0 (profile (n+1) 0 (2*n+2) (letters p) g) + p.wt false =
    moment 0 (profile 1 0 (2*n+2) (entries p) g) := by
  let f := fun i => bar p i + 1
  let v := fun i => p.f i + 1
  let b := p.cost false
  let z := 2*n+2
  have highB (i : Nat) (hi : i<n) : high (n+1) (f i)+b i=high 1 (v i) ∧
      e (f i) (n+1)=e (v i) 1+b i := by
    have := site.mp (p.mem (site.mpr hi))
    simp only [high,e,f,v,b,Perm.cost,bar,Bool.false_eq_true,if_false,e]; grind
  have next (i : Nat) (hi : i+1<n) :
      e (f (i+1)) (f i)+b i=e (v (i+1)) (v i)+b (i+1) := by
    have h := dex_adj p hi
    have r : e (i+1) i=0 := by simp [e]
    unfold Perm.dex at h; rw [r] at h
    have eq (i j : Nat) : e (i+1) (j+1)=e i j := by simp [e]
    unfold f v b; rw [eq,eq]; omega
  have aux (k i x u : Nat) (prev d : Int) (l : Ns) (a : i+k=n) (lg : l.length=k+1)
      (hx : x<z) (hu : u<z) (left : high (n+1) x+prev=high 1 u)
      (terminal : i=n → prev=0)
      (join : i<n → d=0 ∨ e (f i) x+prev=e (v i) u+b i) :
      moment d (profile (n+1) x z ((List.range' i k).map f) l) +
        d*prev + ((List.range' i k).map b).sum =
        moment d (profile 1 u z ((List.range' i k).map v) l) := by
    induction k generalizing i x u prev d l with
    | zero =>
      obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp lg
      have h := blockCost d (n+1) x z 1 u z j prev 0 left
        (by unfold z e; grind) (by right; rw [terminal (by omega)]; simp [e,Nat.not_lt_of_le (Nat.le_of_lt hx),Nat.not_lt_of_le (Nat.le_of_lt hu)])
      simpa [profile] using h
    | succ k ih =>
      have hi : i<n := by omega
      cases l with
      | nil => simp at lg
      | cons j l =>
        have hf : f i<z := by have := bar_lt p hi; unfold f z; omega
        have hv : v i<z := by have := site.mp (p.mem (site.mpr hi)); unfold v z; omega
        have h := blockCost d _ _ _ _ _ _ j _ _ left (highB i hi).2 (join hi)
        have h' := ih (i+1) (f i) (v i) (b i) (d+(j+1:Int)) l (by omega)
          (by simpa using lg) hf hv (highB i hi).1 (by intro eq; have h0 := site.mp (p.mem (site.mpr hi)); simp [b,Perm.cost,e,show ¬i<p.f i by omega]) (fun a => .inr (next i a))
        rw [show d+((j:Int)+1)=d+j+1 by omega,Int.add_mul,Int.one_mul] at h'
        simp only [List.range'_succ,List.map_cons,List.sum_cons,profile,moment_app,blockLen,
          Int.natCast_add,Int.natCast_one,Int.add_assoc] at h' ⊢
        omega
  unfold letters entries Perm.wt
  change _ + ((List.range n).map b).sum = _
  rw [List.range_eq_range']
  simpa only [Int.zero_mul,Int.add_zero] using aux n 0 0 0 0 0 g (by omega) len (by unfold z; omega) (by unfold z; omega)
    (by simp [high]) (fun _ => rfl) (fun _ => .inl rfl)
def decMaj (x : Decor n m) := special n (moment 0 (rawDes x))
def extMaj (x : Extended n m) := moment 0 (extendedDES x)
theorem question2 (x : Decor n m) :
    let y := (decoIso n m).f x
    (decoIso n m).g y=x ∧ extendedDES y=decoratedDEX x ∧ extInd y=decExc x ∧
    extMaj y = decMaj x-decExc x ∧ freq (board n) y.1.w 0=(moving x.1).gaps := by
  refine ⟨Cho.Iso.gf _ _,(decorated_profile x).symm,(extended_stats x).1,?_,(extended_stats x).2⟩
  unfold extMaj; rw [← decorated_profile]
  have h : moment 0 (decoratedDEX x) + x.1.wt false=moment 0 (rawDes x) :=
    telescope x.1 x.2.val x.2.property.1
  unfold decMaj decExc special; split
  · rename_i hz
    have e : x.1.wt false=0 := by simp [Perm.wt,board,hz]
    have b : moment 0 (rawDes x)=0 := by
      have g := x.2.property.1
      obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp (show x.2.val.length=1 by omega)
      unfold rawDes entries; rw [hj,show List.range n=[] by simp [hz]]
      cases j <;> simp [profile,blockD,moment,Orbit.e,moment_app,moment_zeros]
    omega
  · omega
end
end Orbit
