import Major
namespace Orbit
noncomputable section
set_option linter.unusedVariables false
variable {n m i j : Nat}
def maj (n : Nat) (w : Word) : Int :=
  ((List.range (n-1)).map fun (i : Nat) => ((i:Int)+1)*e (w (i+1)) (w i)).sum

theorem parts (n : Nat) (w v : Word) (b : Nat → Int)
    (step : ∀ i, i+1<n → e (v (i+1)) (v i)=b (i+1)+e (w (i+1)) (w i)-b i)
    (last : ∀ i, i+1=n → b i=0) :
    maj n v + ((List.range n).map b).sum = maj n w := by
  have aux (k : Nat) (h : k<n) :
      maj (k+1) v + ((List.range (k+1)).map b).sum =
        maj (k+1) w + ((k:Int)+1)*b k := by
    induction k with
    | zero => simp [maj]
    | succ k ih =>
      have a := ih (by omega)
      simp only [maj,Nat.add_sub_cancel] at a ⊢
      rw [@List.range_succ (k+1),List.map_append,List.sum_append]
      rw [@List.range_succ k] at a ⊢
      simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at a ⊢
      rw [step k h,Int.mul_sub,Int.mul_add,Int.natCast_add,Int.natCast_one,Int.add_mul ((k:Int)+1) 1 (b (k+1)),Int.one_mul]
      omega
  cases n with
  | zero => simp [maj]
  | succ k => simpa [last k rfl] using aux k (by omega)

theorem major (p : Perm (board n)) : maj n (encode p).w=maj n p.f - p.wt false := by
  have u := parts n p.f (encode p).w (p.cost false) (by
    intro i h
    have d := (statistics p).2.2 i (i+1) (edge_adj h)
    unfold Paint.des Perm.dex at d
    rwa [show e (i+1) i=0 by simp [e],Int.sub_zero] at d)
    (by intro i h; have u := site.mp (p.mem (site.mpr (by omega : i<n)))
        simp [Perm.cost,e,show ¬i < p.f i by omega])
  change _ + p.wt false = _ at u; omega

def transposition (h : 3≤n) : Perm (board n) where
  f := sw 0
  perm := by
    have u (i : Nat) (a : i ∈ board n) : sw 0 i ∈ board n := by
      rw [site] at *; unfold sw; grind
    exact bijPerm u (fun i a j b eq => by simpa using congrArg (sw 0) eq)
      (fun i a => ⟨_,u i a,sw2 _ _⟩)
  off := by intro i a; rw [site] at a; unfold sw; grind

theorem nextAdj (h : i+1<n) : forth (board n) i=i+1 :=
  (forth_ok (edge_adj h).1).out (edge_adj h)
theorem nextSeam {n : Nat} : forth (board (n+1)) n=0 := by
  refine (forth_ok (site.mpr (Nat.lt_succ_self n))).out ⟨site.mpr (by omega),site.mpr (by omega),?_⟩
  intro i hi; rw [site] at hi; unfold e; grind

def Matches (p : Perm (board n)) (c : Paint (board n)) :=
  ∀ i, i+1<n → (c.w i > c.w (i+1) ↔ bar p i > bar p (i+1))
theorem obstruction (h : 3≤n) (F : Perm (board n) → Paint (board n))
    (ok : ∀ p, Matches p (F p)) :
    ¬∀ p i, i<n → (F (transport (cyc (board n)) p)).w i=(F p).w (forth (board n) i) := by
  intro bad
  let p := transposition h
  let q := transport (cyc (board n)) p
  have u : p.f 1=0 := by simp [p,transposition,sw]
  have v : p.f 2=2 := by simp [p,transposition,sw]
  have t : p.f 0=1 := by simp [p,transposition,sw]
  have f (i : Nat) (a : i<n) : q.f (forth (board n) i)=forth (board n) (p.f i) := by
    rw [← cyc_f (site.mpr a),← cyc_f (p.mem (site.mpr a))]
    exact transport_eq (cyc _) p _ (site.mpr a)
  have q1 := f 0 (by omega)
  rw [t,nextAdj (by omega : 0+1<n),nextAdj (by omega : 1+1<n)] at q1
  have q0 : q.f 0=0 := by
    have hn : n-1<n := by omega
    have a := f (n-1) hn
    have z : p.f (n-1)=n-1 := by change sw 0 _=_; unfold sw; grind
    have seam : forth (board n) (n-1)=0 := by
      cases n with
      | zero => omega
      | succ k => exact nextSeam
    rwa [z,seam] at a
  have d := (ok q 0 (by omega)).mpr (by unfold bar; rw [q0,q1]; grind)
  have a := bad p 0 (by omega)
  have b := bad p 1 (by omega)
  rw [nextAdj (by omega : 0+1<n)] at a
  rw [nextAdj (by omega : 1+1<n)] at b
  change (F q).w 0=_ at a
  change (F q).w 1=_ at b
  rw [a,b] at d
  have fail := (ok p 1 (by omega)).mp d
  unfold bar at fail; rw [u,v] at fail; grind
end
end Orbit
