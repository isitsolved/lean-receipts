import Profile
namespace CS
open Tree
-- true means left, false means right. Chain order is the number of nodes.
def arm (d : Bool) : Tree → Nat
 | E => 0
 | N u v => (if d then arm d u else arm d v) + 1
def off (d : Bool) (f : Test) : Tree → Nat
 | E => 0
 | N u v => off d f u + off d f v + f (if d then arm d v else arm d u)
def chains (d : Bool) (f : Test) (t : Tree) := off d f t + f (arm d t)
def mult (j : Nat) : Test := fun d => if d=j+1 then 1 else 0
def odds (d : Nat) := d%2
def reflT : Tree → Tree
 | E => E
 | N u v => N (reflT v) (reflT u)

@[simp] theorem refl_refl (t : Tree) : reflT (reflT t) = t := by induction t <;> simp [reflT, *]
@[simp] theorem size_refl (t : Tree) : size (reflT t) = size t := by
  induction t <;> simp [reflT,size, *,Nat.add_comm]
theorem arm_refl (d : Bool) (t : Tree) : arm d (reflT t) = arm (!d) t := by
  induction t <;> cases d <;> simp_all [arm,reflT]
theorem chains_refl (d : Bool) (f : Test) (t : Tree) :
    chains d f (reflT t) = chains (!d) f t := by
  have a : off d f (reflT t) = off (!d) f t := by
    induction t <;> cases d <;> simp_all [off,reflT,arm_refl,Nat.add_comm]
  rw [chains,chains,arm_refl,a]

theorem mass (d : Bool) (t : Tree) : chains d id t = size t := by
  induction t with
  | E => rfl
  | N a b u v =>
    cases d <;> simp [chains,arm,off,size] at * <;> omega
theorem parity (d : Bool) (t : Tree) :
    chains d odds t + 2 * chains d half t = size t := by
  induction t with
  | E => simp [chains,arm,off,size,odds,half]
  | N a b u v =>
    cases d <;> simp [chains,arm,off,size,odds,half] at * <;> omega

theorem red_arm (t : Tree) :
    (if red (toPlane t) then 1 else 0) = arm true t % 2 := by
  induction t with
  | E => rfl
  | N l r ih _ =>
    rw [toPlane,(join_spec _ _).2.1,arm]
    cases h : red (toPlane l) <;> simp [h] at ih ⊢ <;> omega

theorem marked_left (t : Tree) : mark (toPlane t) = chains true half t := by
  induction t with
  | E => rfl
  | N a b ih u =>
    rw [toPlane,(join_spec _ _).2.2.2.2,ih,u,red_arm]
    simp [chains,arm,off,half]; omega

theorem root_group (t : Tree) : endGroup (toPlane t) = arm false t := by
  induction t with
  | E => rfl
  | N a b _ ih => rw [toPlane,(join_groups half _ _).1,ih]; rfl

theorem right_profile (f : Test) (t : Tree) : groups f (toPlane t) = chains false f t := by
  have u : other f (toPlane t) = off false f t := by
    induction t with
    | E => rfl
    | N a b l r =>
      rw [toPlane,(join_groups f _ _).2,groups,root_group,l,r]
      simp [off]; omega
  rw [groups,root_group,u,chains]

theorem edge_total (t : Tree) : groups id t = size t := by
  simpa using (right_profile id (toBin t)).trans (mass false _)
def flip (t : Tree) := toPlane (reflT (toBin t))
theorem swap_stats (t : Tree) :
    flip (flip t) = t ∧ size (flip t) = size t ∧ mark (flip t) = st t ∧ st (flip t) = mark t := by
  have a := right_profile half (toBin t)
  have b := marked_left (toBin t)
  simp only [plane_bin] at a b
  simp [flip,st,marked_left,right_profile,chains_refl,a,b]
end CS
