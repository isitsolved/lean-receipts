import Counting
set_option autoImplicit false
namespace MW

def fac : Nat → Nat
 | 0 => 1
 | n+1 => (n+1)*fac n

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => simp [fac]
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem bin_zero (n) : bin n 0 = 1 := by cases n <;> rfl
theorem bin_out (n k) (h : n<k) : bin n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [bin]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [bin,ih k (by omega),ih (k+1) (by omega)]
theorem diag (n) : bin n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bin,ih,bin_out n _ (by omega)]

theorem factored (a b : Nat) : bin (a+b) a * fac a * fac b = fac (a+b) := by
  induction a generalizing b with
  | zero => simp [bin_zero,fac]
  | succ a ih =>
    induction b with
    | zero => simp [diag,fac]
    | succ b bh =>
      have x := ih (b+1)
      rw [show a+1+b=a+(b+1) by omega] at bh
      rw [show a+1+(b+1)=a+(b+1)+1 by omega,bin,fac.eq_2 a,fac.eq_2 b,fac.eq_2 (a+(b+1))]
      rw [fac.eq_2 a] at bh
      rw [fac.eq_2 b] at x
      calc
        _ = (a+1)*(bin (a+(b+1)) a * fac a * ((b+1)*fac b)) +
            (b+1)*(bin (a+(b+1)) (a+1) * ((a+1)*fac a) * fac b) := by
              rw [Nat.add_mul,Nat.add_mul]; ac_rfl
        _ = _ := by rw [x,bh,← Nat.add_mul,show a+1+(b+1)=a+(b+1)+1 by omega]

theorem nest (i j k : Nat) (u : k ≤ j) (v : j ≤ i) :
    bin (i-k) (j-k) * bin i (i-k) = bin i (i-j) * bin j k := by
  have f (m t : Nat) (h : t ≤ m) : bin m t * fac t * fac (m-t) = fac m := by
    simpa [Nat.add_sub_of_le h] using factored t (m-t)
  have a := f (i-k) (j-k) (by omega)
  have b := f i (i-k) (by omega)
  have c := f i (i-j) (by omega)
  have d := f j k u
  rw [show i-k-(j-k)=i-j by omega] at a
  rw [show i-(i-k)=k by omega] at b
  rw [show i-(i-j)=j by omega] at c
  apply Nat.mul_right_cancel (Nat.mul_pos (Nat.mul_pos (fac_pos k) (fac_pos (j-k))) (fac_pos (i-j)))
  calc
    _ = bin i (i-k) * (bin (i-k) (j-k) * fac (j-k) * fac (i-j)) * fac k := by ac_rfl
    _ = fac i := by rw [a,b]
    _ = bin i (i-j) * fac (i-j) * (bin j k * fac k * fac (j-k)) := by rw [d,c]
    _ = _ := by ac_rfl

def total (n : Nat) (f : Nat → Int) := ((List.range n).map f).sum

theorem head (n) (f : Nat → Int) : total (n+1) f = f 0 + total n (fun k => f (k+1)) := by
  simp [total,List.range_succ_eq_map,Function.comp_def]

theorem tail (n) (f : Nat → Int) : total (n+1) f = total n f + f n := by
  simp [total,List.range_succ]

theorem extotal {n} {f g : Nat → Int} (e : ∀ k, k<n → f k=g k) : total n f=total n g := by
  unfold total
  rw [List.map_congr_left (fun k h => e k (List.mem_range.mp h))]

theorem plus (n) (f g : Nat → Int) :
    total n (fun k => f k + g k) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tail,tail n f,tail n g,ih]; omega

theorem scale (n) (f : Nat → Int) (a : Int) :
    total n (fun k => f k * a) = total n f * a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [tail,tail n f,ih,Int.add_mul]
theorem alternating (j : Nat) :
    total (j+2) (fun k => (-1:Int)^(j+1-k) * bin (j+1) k) = 0 := by
  let f := fun k => (-1:Int)^(j-k) * bin j k
  let a := fun k => (-1:Int)^(j+1-k) * bin j k
  let b := fun k => if k=0 then (0:Int) else f (k-1)
  have e : total (j+2) (fun k => (-1:Int)^(j+1-k) * bin (j+1) k) =
      total (j+2) (fun k => a k + b k) := by
    apply extotal
    intro k h
    cases k with
    | zero => simp [a,b,bin_zero]
    | succ k => simp [a,b,f,bin,Int.mul_add,Int.add_comm]
  rw [e,plus,tail _ a,head _ b]
  have z : total (j+1) a = total (j+1) f * (-1) := by
    rw [← scale]
    apply extotal
    intro k h
    unfold a f
    rw [show j+1-k=(j-k)+1 by omega,Int.pow_succ]
    ac_rfl
  have v : a (j+1)=0 := by simp [a,bin_out j (j+1) (by omega)]
  rw [z,v]
  simp [b]
  change -total (j+1) f + total (j+1) f = 0
  omega

def signed (i j : Nat) (f : Nat → Int) :=
  total (j+1) (fun k => (-1:Int)^(j-k) * bin (i-k) (j-k) * f k)

theorem kill (i j : Nat) (l : j+1≤i) (c : Int) :
    signed i (j+1) (fun k => c * bin i (i-k)) = 0 := by
  unfold signed
  calc
    _ = total (j+2) (fun k => ((-1:Int)^(j+1-k) * bin (j+1) k) * (c * bin i (i-(j+1)))) := by
      apply extotal
      intro k h
      have e := congrArg (fun x : Nat => (x:Int)) (nest i (j+1) k (by omega) l)
      simp only [Int.natCast_mul] at e
      calc
        _ = ((-1:Int)^(j+1-k) * c) * ((bin (i-k) (j+1-k):Int) * bin i (i-k)) := by dsimp only; ac_rfl
        _ = _ := by rw [e]; ac_rfl
    _ = 0 := by rw [scale,alternating,Int.zero_mul]

def translate (i : Nat) (g : Nat → Int) (j : Nat) :=
  total (j+1) (fun k => g k * bin (i-k) (i-j))

theorem inverse (i j : Nat) (l : j ≤ i) (g : Nat → Int) :
    signed i j (translate i g) = g j := by
  induction j generalizing i g with
  | zero => simp [signed,translate,total,bin_zero,diag]
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      let a := fun k => g 0 * (bin (i+1) (i+1-k):Int)
      let b := fun k => if k=0 then (0:Int) else translate i (fun r => g (r+1)) (k-1)
      have e : translate (i+1) g = fun k => a k + b k := by
        funext k
        cases k with
        | zero => simp [translate,a,b,total]
        | succ k =>
          unfold translate
          rw [head]
          simp [a,b,translate]
      have h : signed (i+1) (j+1) (translate (i+1) g) =
          signed (i+1) (j+1) a + signed (i+1) (j+1) b := by
        rw [e]
        unfold signed
        simp only [Int.mul_add,plus]
      rw [h,kill _ _ l,Int.zero_add]
      unfold signed
      rw [head]
      simpa [b,signed] using ih i (by omega) (fun r => g (r+1))

theorem cast_sum (L : List Nat) (f : Nat → Nat) :
    (((L.map f).sum : Nat):Int) = (L.map fun x => (f x:Int)).sum := by
  induction L <;> simp_all

theorem negative (R : Test) (n i j : Nat) (l : j ≤ i) :
    (H R n i j:Int) = ((List.range (j+1)).map fun k =>
      (-1:Int)^(j-k) * bin (i-k) (j-k) * F R n i k).sum := by
  let g := fun k => (H R n i k:Int)
  refine (inverse i j l g).symm.trans ?_
  unfold signed
  apply extotal
  intro k h
  rw [positive R n i k (by omega),cast_sum]
  simp [translate,g,total]
end MW
