import Dyck
set_option autoImplicit false
namespace MW

def excursion : Int → List Int → Prop
 | h,[] => h=0
 | h,d::ds => d≠0 ∧ 0≤h+d ∧ excursion (h+d) ds

def gain : List Int → Nat
 | [] => 0
 | d::ds => d.toNat + gain ds

theorem jump_walk (p : Path) (h : Nat) :
    Walk 0 h p ↔ excursion h (jumps p) := by
  induction p generalizing h with
  | nil => simp [Walk,excursion,jumps]
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    rw [Walk,ih,jumps]
    split
    · rename_i e; subst b
      rw [show h+a-a=h by omega]
      simp
    rw [excursion]
    constructor
    · rintro ⟨v,t⟩
      exact ⟨by omega,by omega,by rwa [show (h:Int)+(a-b)=↑(h+a-b) by omega]⟩
    · rintro ⟨_,v,t⟩
      exact ⟨by omega,by rwa [show (↑(h+a-b):Int)=h+(a-b) by omega]⟩

theorem budget (p : Path) :
    up p = units p + gain (jumps p) ∧ (jumps p).length ≤ p.length ∧
    (Tight p → units p = p.length) := by
  induction p with
  | nil => simp [units,gain,up,jumps]
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    obtain ⟨e,l,t⟩ := ih
    simp only [units,up,jumps,List.length_cons,Tight]
    split <;> (try simp only [gain,List.length_cons]) <;> refine ⟨by omega,by omega,?_⟩ <;>
      intro s <;> have := t s.2 <;> omega

/-- Occupancy of the nonfinal peak positions by nonzero jumps. -/
def slots : Path → List Bool
 | [] => []
 | (a,b)::p => if p=[] then [] else decide (a≠b)::slots p

theorem slots_stats (p : Path) (t : Tight p) :
    (slots p).length=val p ∧ wt (slots p)+suc p=val p ∧
    ((jumps p).length=wt (slots p) ∨ (jumps p).length=wt (slots p)+1) := by
  induction p with
  | nil => simp [slots,suc,val,wt,jumps]
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    by_cases h : p=[]
    · subst p; simp [slots,suc,val,wt,jumps]; split <;> simp_all
    rw [Tight] at t
    have := ih t.2
    have l := List.length_pos_iff.mpr h
    unfold val at *
    by_cases e : a=b
    · have r : a=0 := by omega
      subst b; subst a
      simp [slots,suc,h,wt,jumps]; omega
    · have f : ¬(a=0 ∧ b=0) := by omega
      simp [slots,suc,h,wt,jumps,e,f]
      omega

theorem slots_inj {p q : Path} (t : Tight p) (u : Tight q) (m : p≠[]) (n : q≠[])
    (e : jumps p=jumps q) (s : slots p=slots q) : p=q := by
  induction p generalizing q with
  | nil => contradiction
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    cases q with
    | nil => contradiction
    | cons y q =>
      obtain ⟨c,d⟩ := y
      rw [Tight] at t u
      rw [slots,slots] at s
      rw [jumps,jumps] at e
      split at s <;> split at s <;> try contradiction
      · subst p; subst q; simp only [jumps] at e
        split at e <;> split at e <;> simp_all only [List.cons.injEq] <;> grind
      · simp only [List.cons.injEq,decide_eq_decide] at s
        have v : jumps p = jumps q := by split at e <;> split at e <;> grind
        have z : a=c ∧ b=d := by split at e <;> split at e <;> grind
        rw [z.1,z.2,ih t.2 u.2 (by assumption) (by assumption) v s.2]

theorem realize (s : List Bool) (ds : List Int) (nz : ∀ d ∈ ds, d≠0)
    (l : ds.length=wt s ∨ ds.length=wt s+1) :
    ∃ p : Path, p≠[] ∧ Tight p ∧ slots p=s ∧ jumps p=ds := by
  have peak (d : Int) (h : d≠0) : ∃ a b : Nat, (a=0 ∨ b=0) ∧ a≠b ∧ (a:Int)-b=d :=
    ⟨d.toNat,(-d).toNat,by omega,by omega,by omega⟩
  induction s generalizing ds with
  | nil =>
    cases ds with
    | nil => exact ⟨[(0,0)],by simp [Tight,slots,jumps]⟩
    | cons d ds =>
      have : ds=[] := by simp [wt] at l; simpa using l
      subst ds
      obtain ⟨a,b,t,e,r⟩ := peak d (nz d List.mem_cons_self)
      exact ⟨[(a,b)],by simp [Tight,t,slots,jumps,e,r]⟩
  | cons x s ih =>
    cases x with
    | false =>
      obtain ⟨p,h,t,f,g⟩ := ih ds nz (by simpa [wt] using l)
      exact ⟨(0,0)::p,by simp [Tight,t,slots,h,f,jumps,g]⟩
    | true =>
      cases ds with
      | nil => simp [wt] at l; omega
      | cons d ds =>
        obtain ⟨a,b,t,e,r⟩ := peak d (nz d List.mem_cons_self)
        obtain ⟨p,h,u,f,g⟩ := ih ds (fun x z => nz x (List.mem_cons_of_mem _ z))
          (by simp [wt] at l; omega)
        exact ⟨(a,b)::p,by simp [Tight,t,u,slots,h,e,f,jumps,g,r]⟩
end MW
