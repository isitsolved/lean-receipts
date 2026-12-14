import Paths
namespace FL

def words : Seq → List Seq
  | [] => [[]]
  | a::as => (List.range (a+1)).flatMap (fun x => (words as).map (List.cons x))

theorem included {u x : Seq} {l : Nat} (h : Fits l u x) : x ∈ words u := by
  induction u generalizing x l with
  | nil => cases x <;> simp [words,Fits] at *
  | cons a as ih =>
    cases x with
    | nil => simp [Fits] at h
    | cons b bs =>
      rw [Fits] at h
      rw [words,List.mem_flatMap]
      exact ⟨b,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨bs,ih h.2.2,rfl⟩⟩

def uniq : List Seq → List Seq
  | [] => []
  | x::xs => if x ∈ xs then uniq xs else x :: uniq xs

theorem uniq_spec (l : List Seq) : (uniq l).Nodup ∧ ∀ x, x ∈ uniq l ↔ x ∈ l := by
  induction l with
  | nil => simp [uniq]
  | cons a l ih =>
    rw [uniq]
    split
    · rename_i h
      refine ⟨ih.1,fun x => ?_⟩
      rw [ih.2,List.mem_cons]
      exact ⟨Or.inr,fun t => t.elim (fun e => e.symm ▸ h) id⟩
    · rename_i h
      simp [List.nodup_cons,ih.1,ih.2,h]

def test : Nat → Seq → Seq → Bool
  | _, [], [] => true
  | l, a::as, b::bs => decide (l ≤ b ∧ b ≤ a) && test b as bs
  | _,_,_ => false

theorem test_iff (l : Nat) (u x : Seq) : test l u x = true ↔ Fits l u x := by
  induction u generalizing l x with
  | nil => cases x <;> simp [test,Fits]
  | cons a as ih => cases x <;> simp [test,Fits,ih,and_assoc]

abbrev Restriction := Seq → Seq → Bool

def joint (c b : Seq) (F : Restriction) (i j : Nat) : List Seq :=
  (uniq (words b)).filter (fun s => test 1 b s && F (widths s) (other c s) &&
    decide (start c s = i) && decide (returns c b s = j))

theorem joint_iff {c b s : Seq} {F : Restriction} {i j : Nat} :
    s ∈ joint c b F i j ↔ Bounded b s ∧ F (widths s) (other c s) = true ∧
      start c s = i ∧ returns c b s = j := by
  simp only [joint,List.mem_filter,(uniq_spec _).2,Bool.and_eq_true,test_iff,
    decide_eq_true_eq,and_assoc]
  exact ⟨fun h => h.2,fun h => ⟨included h.1,h⟩⟩

theorem joint_unique (c b : Seq) (F : Restriction) (i j : Nat) :
    (joint c b F i j).Nodup :=
  List.Pairwise.filter _ (uniq_spec _).1

theorem joint_map {c b s : Seq} {F : Restriction} {i j : Nat}
    (hc : Palette c) (hb : Boundary b) (h : s ∈ joint c b F i j) :
    transform c b s ∈ joint c b F j i ∧ transform c b (transform c b s) = s := by
  obtain ⟨w,f,r,t⟩ := joint_iff.mp h
  obtain ⟨a,l,o,e,x,y⟩ := symmetry hc hb w
  exact ⟨joint_iff.mpr ⟨a,by rw [l,o]; exact f,x.trans t,y.trans r⟩,e⟩

theorem distribution {c b : Seq} (hc : Palette c) (hb : Boundary b)
    (F : Restriction) (i j : Nat) :
    (joint c b F i j).length = (joint c b F j i).length := by
  have nd : ((joint c b F i j).map (transform c b)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (joint_unique c b F i j)
    intro x y hx hy ne eq
    have e := congrArg (transform c b) eq
    rw [(joint_map hc hb hx).2,(joint_map hc hb hy).2] at e
    exact ne e
  have perm := (List.perm_ext_iff_of_nodup nd (joint_unique c b F j i)).mpr (by
    intro x; rw [List.mem_map]
    constructor
    · rintro ⟨y,h,rfl⟩; exact (joint_map hc hb h).1
    · intro h; exact ⟨_,joint_map hc hb h⟩)
  simpa using perm.length_eq
end FL
