import Commute
namespace Cho
open H
-- Positions are zero based. The greatest position is at the head.
inductive Letter where
 | dot
 | edge (left : Nat) (a b : Bool)
 deriving DecidableEq,Repr
open Letter
abbrev Word := List Letter
def pins : Word → List Nat
 | [] => []
 | dot::p => pins p
 | edge j _ _::p => j::p.length::pins p
def earlier : Word → Prop
 | [] => True
 | dot::p => earlier p
 | edge j _ _::p => j<p.length ∧ earlier p
def valid (p : Word) := earlier p ∧ (pins p).Nodup
def free : Word → List Nat
 | [] => []
 | dot::p => p.length :: free p
 | edge j _ _::p => (free p).erase j
variable {p : Word} {n k i j : Nat}
theorem smallFree (h : i ∈ free p) : i<p.length := by
  induction p with
  | nil => contradiction
  | cons c p ih =>
    rw [List.length_cons]; cases c with
    | dot => rcases List.mem_cons.mp h with e|e
             · omega
             · have := ih e; omega
    | edge j a b =>
      have := ih (List.mem_of_mem_erase h); omega
theorem sortedFree (p : Word) : (free p).Pairwise (· > ·) := by
  induction p with
  | nil => simp [free]
  | cons c p ih =>
    cases c with
    | dot => exact List.pairwise_cons.mpr ⟨fun _ h => smallFree h,ih⟩
    | edge j a b => exact ih.erase _
theorem uniqFree (p : Word) : (free p).Nodup :=
  (sortedFree p).imp (fun h => Nat.ne_of_gt h)
theorem smallPin (v : earlier p) (h : i ∈ pins p) : i<p.length := by
  induction p with
  | nil => contradiction
  | cons c p ih =>
    rw [List.length_cons]; cases c with
    | dot => have := ih v h; omega
    | edge j a b =>
      rw [earlier] at v
      simp only [pins,List.mem_cons] at h
      rcases h with e|e|e
      · omega
      · omega
      · have := ih v.2 e; omega
theorem free_iff (v : earlier p) : i ∈ free p ↔ i<p.length ∧ i ∉ pins p := by
  induction p with
  | nil => simp [free]
  | cons c p ih =>
    cases c with
    | dot =>
      have : p.length ∉ pins p := fun h => (Nat.lt_irrefl _) (smallPin (p:=p) v h)
      simp [free,pins,ih v]; grind
    | edge j a b =>
      simp only [earlier] at v
      simp [free,(uniqFree p).mem_erase_iff,pins,ih v.2]; grind
@[simp] theorem dot_ok : valid (dot::p) ↔ valid p := Iff.rfl
@[simp] theorem edge_ok {a b : Bool} : valid (edge j a b::p) ↔ valid p ∧ j ∈ free p := by
  by_cases v : earlier p
  · have u : p.length ∉ pins p := fun h => (Nat.lt_irrefl _) (smallPin (p:=p) v h)
    simp [valid,earlier,pins,v,u,free_iff v]; grind
  · simp [valid,earlier,v]

def Match (n k : Nat) := {w : Word // valid w ∧ w.length=n ∧ (free w).length=k}
def code {n k : Nat} : H n k → Word
 | nil => []
 | up p => dot::code p
 | dn p t b => edge ((free (code p))[t.rank]?.getD 0) t.a b::code p
theorem rank_le (t : Tile k) : t.rank≤k := by
  unfold Tile.rank; have := t.bd; split <;> omega
theorem code_ok (x : H n k) :
    valid (code x) ∧ (code x).length=n ∧ (free (code x)).length=k := by
  induction x with
  | nil => simp [valid,earlier,pins,free,code]
  | up p ih => simp [code,free,ih]
  | @dn n k p t b ih =>
    have u : t.rank<(free (code p)).length := by rw [ih.2.2]; exact Nat.lt_succ_of_le (rank_le t)
    have f := List.getElem_mem u
    simp [code,List.getElem?_eq_getElem u,ih,f,free,List.length_erase_of_mem f]
def decode (x : H n k) : Match n k := ⟨code x,code_ok x⟩
theorem index_code (p : H n (k+1)) (t : Tile k) :
    (free (code p)).idxOf ((free (code p))[t.rank]?.getD 0) = t.rank := by
  have v : t.rank < (free (code p)).length := by
    rw [(code_ok p).2.2]; exact Nat.lt_succ_of_le (rank_le t)
  simp [List.getElem?_eq_getElem v,(uniqFree _).idxOf_getElem]
theorem unique_code (x y : H n k) (e : code x=code y) : x=y := by
  induction x with
  | nil => cases y; rfl
  | up p ih =>
    cases y with
    | up v => exact congrArg up (ih _ (List.cons.inj e).2)
    | dn => simp [code] at e
  | dn p t b ih =>
    cases y with
    | up => simp [code] at e
    | dn v u c =>
      have z := ih _ (List.cons.inj e).2
      subst v
      simp only [code,List.cons.injEq,Letter.edge.injEq] at e
      have j := congrArg (free (code p)).idxOf e.1.1
      rw [index_code,index_code] at j
      rcases t with ⟨a,i,hi⟩
      rcases u with ⟨d,r,hr⟩
      simp only at e
      obtain ⟨⟨_,rfl,rfl⟩,_⟩ := e
      cases a <;> simp [Tile.rank] at j <;> have : i=r := by omega
      all_goals subst r; rfl

def build (p : Word) (v : valid p) :
    {x : H p.length (free p).length // code x=p} := by
  match p with
  | [] => exact ⟨nil,rfl⟩
  | c::p =>
    cases c with
    | dot =>
      obtain ⟨x,e⟩ := build p v
      exact ⟨up x,congrArg (dot :: ·) e⟩
    | edge j a b =>
      obtain ⟨ok,m⟩ := edge_ok.mp v
      obtain ⟨x,e⟩ := build p ok
      have u := List.idxOf_lt_length_iff.mpr m
      have z := List.length_erase_of_mem m
      rw [free,z,List.length_cons]
      generalize q : (free p).length = l at x e u ⊢
      cases l with
      | zero => omega
      | succ l =>
        let t : Tile l := ⟨a,if a then l-(free p).idxOf j else (free p).idxOf j,by split <;> omega⟩
        have r : t.rank = (free p).idxOf j := by cases a <;> simp [Tile.rank,t] <;> omega
        have lt := List.idxOf_lt_length_iff.mpr m
        refine ⟨dn x t b,?_⟩
        simp [code,e,r,List.getElem?_eq_getElem lt,List.getElem_idxOf,t]
def encode (y : Match n k) : H n k := by
  rcases y with ⟨p,v,a,b⟩
  subst n; subst k
  exact (build p v).val
theorem decode_encode (y : Match n k) : decode (encode y)=y := by
  rcases y with ⟨p,v,a,b⟩
  subst n; subst k
  apply Subtype.ext
  exact (build p v).property
theorem encode_decode (x : H n k) : encode (decode x)=x :=
  unique_code _ _ (congrArg (fun y : Match n k => y.val) (decode_encode (decode x)))
def coding (n k : Nat) : Iso (Match n k) (H n k) := ⟨encode,decode,decode_encode,encode_decode⟩
end Cho
