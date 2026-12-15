import Finite
namespace LF
def cross (m : Nat) (X Y : List W) := X.flatMap fun a => Y.map (fun b => a ++ m::b)

def gen : Nat → W → List W
  | _, [] => [[]]
  | 0, _::_ => []
  | k+1, m::s => (cuts s).flatMap (fun p => cross m (gen k p.1) (gen k p.2))

variable {s x y : W} {m k : Nat}
theorem fixed {a b c d : W} (ha : m ∉ a) (hc : m ∉ c)
    (e : a ++ m::b = c ++ m::d) : a=c ∧ b=d := by
  rcases List.append_eq_append_iff.mp e with ⟨l,rfl,h⟩|⟨l,rfl,h⟩
  · cases l with
    | nil => simp_all
    | cons => cases h; simp at hc
  · cases l with
    | nil => simp_all
    | cons => cases h; simp at ha

theorem eq_part {u v : W} (hu : good u) (hv : good v) (a : x.Perm u) (b : x.Perm v) :
    u = v :=
  List.Perm.eq_of_pairwise (le:=(· < ·)) (by intros; omega) hu hv (a.symm.trans b)

theorem gen_ok (h : good s) (l : s.length ≤ k) :
    (gen k s).Nodup ∧ ∀ x, x ∈ gen k s ↔ x.Perm s := by
  induction k generalizing s with
  | zero =>
    have : s = [] := by simpa using l
    subst s; simp [gen]
  | succ k ih =>
    cases s with
    | nil => simp [gen]
    | cons m s =>
      obtain ⟨ms,hs⟩ := List.pairwise_cons.mp h
      have sub (a : W) (w : a.Sublist s) :=
        ih (s:=a) (good.sub hs w) (by have := w.length_le; simp at l; omega)
      have ex (p : Parts) (u : p ∈ cuts s) (a : W) (ha : a ∈ gen k p.1) :
          m ∉ a := by
        have z := (mem_cuts.mp u).sub.1
        exact fun e => Nat.lt_irrefl _ (ms _ (z.subset (((sub _ z).2 _).mp ha |>.subset e)))
      rw [gen]
      constructor
      · apply unique_flat (unique_cuts hs)
        · intro p u
          obtain ⟨a,b⟩ := (mem_cuts.mp u).sub
          apply unique_flat (sub _ a).1
          · intro i _
            apply unique_map (sub _ b).1
            intro x _ y _ hy; simpa using hy
          · intro i hi j hj z hz wz
            obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
            obtain ⟨y,_,e⟩ := List.mem_map.mp wz
            exact (fixed (ex p u i hi) (ex p u j hj) e.symm).1
        · intro p u q v z hz wz
          obtain ⟨a,b⟩ := (mem_cuts.mp u).sub
          obtain ⟨c,d⟩ := (mem_cuts.mp v).sub
          obtain ⟨i,hi,t⟩ := List.mem_flatMap.mp hz
          obtain ⟨j,hj,r⟩ := List.mem_flatMap.mp wz
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp t
          obtain ⟨y,hy,e⟩ := List.mem_map.mp r
          obtain ⟨rfl,rfl⟩ := fixed (ex p u i hi) (ex q v j hj) e.symm
          apply Prod.ext
          · exact eq_part (good.sub hs a) (good.sub hs c)
              (((sub _ a).2 _).mp hi) (((sub _ c).2 _).mp hj)
          · exact eq_part (good.sub hs b) (good.sub hs d)
              (((sub _ b).2 _).mp hx) (((sub _ d).2 _).mp hy)
      · intro w
        rw [List.mem_flatMap]
        constructor
        · rintro ⟨p,hp,u⟩
          obtain ⟨a,ha,v⟩ := List.mem_flatMap.mp u
          obtain ⟨b,hb,rfl⟩ := List.mem_map.mp v
          have r := mem_cuts.mp hp
          have t := ((sub _ r.sub.1).2 _).mp ha
          have z := ((sub _ r.sub.2).2 _).mp hb
          exact List.perm_middle.trans (.cons m ((t.append z).trans r.perm))
        · intro e
          obtain ⟨a,b,rfl,_⟩ := List.eq_append_cons_of_mem (e.symm.subset List.mem_cons_self)
          have r : (a++b).Perm s := (List.perm_middle.symm.trans e).cons_inv
          obtain ⟨x,y,t,p,q⟩ := find_cut r hs
          exact ⟨(x,y),mem_cuts.mpr t,List.mem_flatMap.mpr
            ⟨a,((sub _ t.sub.1).2 _).mpr p,List.mem_map.mpr
              ⟨b,((sub _ t.sub.2).2 _).mpr q,rfl⟩⟩⟩

def pool (s : W) := gen s.length s
theorem pool_mem (h : good s) : x ∈ pool s ↔ x.Perm s :=
  (gen_ok h (Nat.le_refl _)).2 _
theorem total_perm {U V : List W} (p : U.Perm V) (f : W → Rat) :
    total U f = total V f := by
  induction p <;> simp_all only [total_cons,total_nil] <;> grind
theorem total_pool (h : good s) (l : s.length ≤ k) (f : W → Rat) :
    total (gen k s) f = total (pool s) f := by
  have a := gen_ok h l
  have b := gen_ok h (Nat.le_refl _)
  exact total_perm ((List.perm_ext_iff_of_nodup a.1 b.1).mpr
    (fun x => (a.2 x).trans (b.2 x).symm)) _
theorem pool_cut (h : good s) (m : Nat) (f : W → Rat) :
    total (pool (m::s)) f =
    part s (fun a b => total (pool a) (fun x => total (pool b) (fun y => f (x++m::y)))) := by
  rw [pool,List.length_cons,gen,total_flat,← total_part]
  apply total_congr
  intro p hp
  obtain ⟨a,b⟩ := (mem_cuts.mp hp).sub
  simp only [cross,total_flat,total_map,total_pool (h.sub a) a.length_le,total_pool (h.sub b) b.length_le]
end LF
