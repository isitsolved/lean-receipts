import Consequences
namespace Orbit
noncomputable section
open Cho Classical
set_option linter.unusedVariables false
variable {X Y T : Type} {n m : Nat}
def dedup : List X → List X
  | [] => []
  | x::xs => let t := dedup xs; if x ∈ t then t else x::t
theorem dedup_ok (l : List X) : (dedup l).Nodup ∧ ∀ x, x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons x l ih =>
    rw [dedup]; split
    · exact ⟨ih.1,by intro y; rw [ih.2,List.mem_cons]; grind⟩
    · exact ⟨List.nodup_cons.mpr ⟨by assumption,ih.1⟩,by simp [ih.2]⟩
def all (p : Pool X) := dedup p.items
theorem full (p : Pool X) (x : X) : x ∈ all p := (dedup_ok _).2 x |>.mpr (p.full _)
def sumOver (p : Pool X) (f : X → Int) := ((all p).map f).sum
theorem reindex (h : Iso X Y) (p : Pool X) (q : Pool Y) (f : X → Int) (g : Y → Int)
    (u : ∀ x, f x=g (h.f x)) : sumOver p f=sumOver q g := by
  have a : ((all p).map h.f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun {x y} ne e => ne (by rw [← h.gf x,e,h.gf])) (dedup_ok _).1
  have b : ((all p).map h.f).Perm (all q) :=
    (List.perm_ext_iff_of_nodup a (dedup_ok _).1).mpr (fun y =>
      ⟨fun _ => full _ _,fun _ => List.mem_map.mpr ⟨_,full _ _,h.fg y⟩⟩)
  have := sumPerm (b.map g)
  rw [List.map_map,show g ∘ h.f=f from funext (fun x => (u x).symm)] at this
  exact this
def poolP (s : Board) : Pool (Perm s) :=
  Classical.choice (finite_from (fun x : Perm s => s.l.map x.f) (tuples s.l s.l.length)
    (by intro x y h; exact Perm.ext (List.map_inj_left.mp h))
    (by intro x; have a := tuples_ok s.l (s.l.map x.f) (fun _ h => x.perm.mem_iff.mp h)
        simpa using a))
def poolG (n m : Nat) : Pool (Gaps n m) :=
  Classical.choice (finite_from (fun x : Gaps n m => x.val) (tuples (List.range (m+1)) (n+1))
    (fun _ _ h => Subtype.ext h) (by
      intro x
      have sub (l : List Nat) (i : Nat) (h : i ∈ l) : i ≤ l.sum := by
        induction l with
        | nil => contradiction
        | cons a l ih =>
          rw [List.sum_cons]; rcases List.mem_cons.mp h with rfl|u
          · omega
          · have := ih u; omega
      suffices v : x.val ∈ tuples (List.range (m+1)) x.val.length by rwa [x.property.1] at v
      apply tuples_ok; intro i h; rw [List.mem_range]
      have := sub x.val i h; rw [x.property.2] at this; omega))
def poolC (s : Board) := (poolP s).via encode (fun x => ⟨_,onto x⟩)
def poolD (n m : Nat) : Pool (Decor n m) := (poolP (board n)).prod (poolG n m)
def poolE (n m : Nat) : Pool (Extended n m) := (poolC (board n)).prod (poolG n m)
def descent (n : Nat) (w : Word) : List Int :=
  (List.range (n-1)).map fun i => e (w (i+1)) (w i)

theorem eulerian (n : Nat) (F : List Int → Int → Int → Nat → Int) :
    sumOver (poolP (board n)) (fun p =>
      F (descent n (bar p)) (maj n p.f - p.wt false) (p.wt false) (moving p).gaps) =
    sumOver (poolC (board n)) (fun c =>
      F (descent n c.w) (maj n c.w) c.wt (freq (board n) c.w 0)) := by
  apply reindex (phi (board n))
  intro p
  have h : descent n (bar p)=descent n (encode p).w := by
    apply List.map_congr_left
    intro i hi
    have e : i+1<n := by rw [List.mem_range] at hi; omega
    exact ((statistics p).2.2 i (i+1) (edge_adj e) |>.trans (dex_adj p e)).symm
  simp only [phi,h,major,(statistics p).1,(statistics p).2.1]

theorem binomial (n m : Nat) (F : List Int → Int → Int → Nat → Int) :
    sumOver (poolD n m) (fun x =>
      F (decoratedDEX x) (decMaj x-decExc x) (decExc x) (moving x.1).gaps) =
    sumOver (poolE n m) (fun x =>
      F (extendedDES x) (extMaj x) (extInd x) (freq (board n) x.1.w 0)) := by
  apply reindex (decoIso n m)
  intro x
  obtain ⟨_,a,b,c,d⟩ := question2 x
  rw [a,b,c,d]
end
end Orbit
