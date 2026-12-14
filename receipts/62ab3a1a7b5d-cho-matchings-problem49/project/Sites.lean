import Weights
namespace Cho
variable {n k : Nat}
open H
abbrev Site := Nat × Nat
-- Latest closing first, with s additional up steps to the right.
def sites {n k : Nat} : H n k → Nat → List Site
 | nil,_ => []
 | up p,s => sites p (s+1)
 | @dn _ h p _ _,s => (h,s)::sites p s
theorem site_size (p : H n k) (s : Nat) : (sites p s).length=downs p := by
  induction p generalizing s <;> simp [sites,downs, *]
theorem site_shape (p : H n k) (s : Nat) : sites (dual p) s=sites p s := by
  induction p generalizing s <;> simp [sites,dual, *]

def Same (l : List Site) := ∀ j, (∃ x ∈ l, x.1=j) ↔ ∃ x ∈ l, 2*x.2=j
def EvenH (l : List Site) := ∀ x ∈ l, ∃ d : Nat, x.1=2*d
def earlierThan (x y : Site) := y.1≤x.1 ∧ x.1+x.2<y.1+y.2
theorem bounds (p : H n k) (s : Nat) :
    ∀ x ∈ sites p s, k+s ≤ x.1+x.2 ∧ x.2≤s+n := by
  induction p generalizing s with
  | nil => simp [sites]
  | up p ih =>
    intro x h; have := ih (s+1) x h; omega
  | dn p _ _ ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl|u
    · simp
    · have := ih s _ u; omega
theorem ordered (p : H n k) (s : Nat) (e : EvenH (sites p s)) :
    (∀ x ∈ sites p s, x.1 ≤ k) ∧ (sites p s).Pairwise earlierThan := by
  induction p generalizing s with
  | nil => simp [sites]
  | up p ih =>
    obtain ⟨u,v⟩ := ih (s+1) e
    exact ⟨fun x h => Nat.le_succ_of_le (u x h),v⟩
  | @dn n k p t b ih =>
    obtain ⟨u,v⟩ := ih s (fun x h => e x (List.mem_cons_of_mem _ h))
    obtain ⟨d,a⟩ := e (k,s) List.mem_cons_self
    have low (x) (w : x ∈ sites p s) : x.1≤k := by
      have := u x w
      obtain ⟨f,g⟩ := e x (List.mem_cons_of_mem _ w)
      simp only at a
      omega
    rw [sites,List.pairwise_cons]
    refine ⟨?_,⟨?_,v⟩⟩
    · intro x h
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.le_refl _
      · exact low x h
    · intro x h
      have := bounds p s x h
      exact ⟨low _ h,by simp; omega⟩

theorem squeeze {l : List Site} (o : l.Pairwise earlierThan) (a : Same l)
    (d : Nat) (b : ∀ x ∈ l, ∀ y ∈ l, x.2≤y.2+d) :
    ∀ x ∈ l, ∀ y ∈ l, x.2≤y.2 := by
  induction d with
  | zero => exact b
  | succ d ih =>
    apply ih
    intro x u y v
    obtain ⟨i,hi,e⟩ := (a _).mpr ⟨x,u,rfl⟩
    obtain ⟨j,hj,f⟩ := (a _).mpr ⟨y,v,rfl⟩
    have r := b j hj i hi
    have order : earlierThan i j ∨ i=j ∨ earlierThan j i := by
      obtain ⟨m,hm,rfl⟩ := List.mem_iff_getElem.mp hi
      obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hj
      rcases Nat.lt_trichotomy m n with t|t|t
      · exact .inl (List.pairwise_iff_getElem.mp o m n hm hn t)
      · subst n; exact .inr (.inl rfl)
      · exact .inr (.inr (List.pairwise_iff_getElem.mp o n m hn hm t))
    unfold earlierThan at order
    rcases order with w|rfl|w <;> omega
theorem rigid (p : H n k) (s : Nat) (a : Same (sites p s)) :
    downs p≤1 ∧ ∀ x ∈ sites p s, x.1=2*x.2 := by
  have e : EvenH (sites p s) := by
    intro x h
    obtain ⟨y,_,u⟩ := (a _).mp ⟨x,h,rfl⟩
    exact ⟨_,u.symm⟩
  have o := (ordered p s e).2
  have r := squeeze o a (s+n) (fun x hx y _ => by have := bounds p s x hx; omega)
  constructor
  · rw [← site_size p s]
    generalize sites p s = l at o r ⊢
    match l with
    | [] | [_] => simp
    | x::y::l =>
      have q := (List.pairwise_cons.mp o).1 y List.mem_cons_self
      have := r y (by simp) x (by simp)
      unfold earlierThan at q; omega
  · intro x hx
    obtain ⟨y,hy,u⟩ := (a _).mp ⟨x,hx,rfl⟩
    have := r x hx y hy; have := r y hy x hx; omega

def parts {n k : Nat} : H n k → Nat → List W
 | nil,_ => []
 | up p,s => parts p (s+1)
 | dn p t b,s => ⟨bit t.a,bit b,t.cost + if b then 2*s else 0⟩ :: parts p s
def plus (u v : W) : W := ⟨u.a+v.a,u.c+v.c,u.w+v.w⟩
def cap (x : Site) : W := ⟨1,1,2*(x.1+x.2)⟩
theorem multivariate (p : H n k) (s : Nat) :
    List.zipWith plus (parts p s) (parts (dual p) s) = (sites p s).map cap := by
  induction p generalizing s with
  | nil => rfl
  | up p ih => exact ih _
  | dn p t b ih =>
    have u := t.total
    have := bn t.a
    cases b <;> simp [dual,parts,sites,cap,plus,ih,Tile.rev] at * <;> omega
def total : List W → W
 | [] => ⟨0,0,0⟩
 | x::xs => plus (total xs) x
theorem parts_total (p : H n k) (s : Nat) :
    total (parts p s) = (val p).raise (2*s*(val p).c) := by
  induction p generalizing s with
  | nil => simp [total,parts,val,W.raise]
  | up p ih => simp [parts,ih,val,W.raise,Nat.add_mul,Nat.mul_add]; omega
  | dn p t b ih =>
    cases b <;> simp [parts,ih,val,W.raise,plus,total,Nat.mul_add] <;> omega
def localSwap {n k : Nat} : H n k → H n k
 | nil => nil
 | up p => up (localSwap p)
 | dn p t b => dn (localSwap p) (changeBit t b) t.a
theorem local_twice (p : H n k) : localSwap (localSwap p) = p := by
  induction p with
  | nil => rfl
  | up p ih => simp [localSwap,ih]
  | dn p t b ih =>
    rcases t with ⟨a,i,v⟩; cases a <;> cases b <;> simp [localSwap,changeBit,ih] <;> omega
theorem local_path (p : H n k) : path (localSwap p)=path p := by
  induction p <;> simp [localSwap,path, *]
theorem local_parts (p : H n k) (s : Nat) (a : ∀ x ∈ sites p s, x.1=2*x.2) :
    parts (localSwap p) s = (parts p s).map W.sw := by
  induction p generalizing s with
  | nil => rfl
  | up p ih => exact ih _ a
  | @dn n k p t b ih =>
    have z : k=2*s := a (k,s) List.mem_cons_self
    have u := ih s (fun x h => a x (List.mem_cons_of_mem _ h))
    rcases t with ⟨c,i,v⟩
    cases c <;> cases b <;> simp [localSwap,parts,u,W.sw,changeBit,Tile.cost,Tile.rank] <;> omega
end Cho
