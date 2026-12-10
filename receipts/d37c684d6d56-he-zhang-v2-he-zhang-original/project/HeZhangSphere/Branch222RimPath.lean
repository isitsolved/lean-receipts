import HeZhangSphere.Branch330Split

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330 Matrix
open scoped Matrix
variable {n : ℕ} {G : Map n}

def PrimalPath (D : Fin n → Prop) (x y : Fin n) :=
  Relation.ReflTransGen (fun a b => b ∈ G.neighbors a ∧ D a ∧ D b) x y

private theorem along_rim {D : Fin n → Prop} {q : Face G} (all : ∀ x ∈ q.val, D x)
    {x y : Fin n} (xq : x ∈ q.val) (yq : y ∈ q.val) : PrimalPath (G := G) D x y := by
  let L (v : Fin n) := PrimalPath (G := G) D x v
  have step (d) (mem : d ∈ darts q.val) : L d.1 = L d.2 := by
    obtain ⟨a,b⟩ := dart_ends mem
    have adj := (dart_iff (G := G)).mpr ⟨_,List.mem_toFinset.mp q.property,mem⟩
    exact propext ⟨fun path => path.tail ⟨adj,all _ a,all _ b⟩,
      fun path => path.tail ⟨G.symmetric _ _ adj,all _ b,all _ a⟩⟩
  exact Eq.mp (rim_value L _ step xq yq) (show L x from .refl)

theorem center_projection {D : Site G → Prop} {a b : Fin n} (walk : Via D (center a) (center b))
    (rim : ∀ g : Face G, D (corner g) → ∀ x ∈ g.val, D (center x)) :
    PrimalPath (G := G) (fun x => D (center x)) a b := by
  let Q := fun x => D (center x)
  have go {t} (p : Relation.ReflTransGen (fun i j => Spoke i j ∧ D i ∧ D j) (center a) t) :
      ∀ v, Foot t v → PrimalPath (G := G) Q a v := by
    induction p with
    | refl => rintro v rfl; exact .refl
    | tail _ last ih =>
      obtain ⟨st,hi,hj⟩ := last
      cases st with
      | out hv => rintro v rfl; exact ih _ hv
      | back hv => intro v vg; exact (ih _ rfl).trans (along_rim (fun x hx => rim _ hj x hx) hv vg)
      | across adj => rintro v rfl; exact (ih _ rfl).tail ⟨adj,hi,hj⟩
  exact go walk.2 b rfl

abbrev primalDiv (G : Map n) := (incidence (K := ZMod 2) (src G) (dst G))ᵀ.mulVecLin

private theorem one_edge (e : Edge G) (x : Fin n) : primalDiv G (fun d => if d = e then 1 else 0) x =
    (if src G e = x then 1 else 0) - (if dst G e = x then 1 else 0) := by
  simp only [primalDiv,mulVecLin_apply,mulVec,dotProduct,transpose_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,incidence]

theorem path_flow {D : Fin n → Prop} {x y} (p : PrimalPath (G := G) D x y) :
    ∃ f : Edge G → ZMod 2, (∀ d, f d ≠ 0 → D (src G d) ∧ D (dst G d)) ∧
      ∀ v, primalDiv G f v = (if x = v then 1 else 0) - (if y = v then 1 else 0) := by
  induction p with
  | refl => exact ⟨0,by simp,by simp⟩
  | @tail a b _ last ih =>
    obtain ⟨adj,ha,hb⟩ := last
    let e := undirected (dartOf G adj)
    have ends : (src G e = a ∧ dst G e = b) ∨ (src G e = b ∧ dst G e = a) := by
      unfold src dst; rw [show e.val.val = edge a b from edge_pair _]; unfold edge; split <;> simp
    let bump (d : Edge G) : ZMod 2 := if d = e then 1 else 0
    have amount (v : Fin n) : primalDiv G bump v = (if a = v then 1 else 0) - (if b = v then 1 else 0) := by
      rw [show bump = _ from rfl,one_edge]
      rcases ends with ⟨hs,hd⟩|⟨hs,hd⟩ <;> rw [hs,hd] <;> split_ifs <;> decide
    obtain ⟨f,mem,bound⟩ := ih
    refine ⟨f+bump,?_,fun v => by rw [map_add,Pi.add_apply,bound,amount]; ring⟩
    intro d ne
    by_cases eq : d = e
    · subst d; rcases ends with ⟨hs,hd⟩|⟨hs,hd⟩ <;> simp [hs,hd,ha,hb]
    · exact mem _ (by simpa [bump,eq] using ne)

/-- Adding the two edges through b to a path joining its flanks produces
a mod-two facial potential. At b its only jumps are across those two edges. -/
theorem flank_potential {D : Fin n → Prop} {b x y : Fin n} (xb : x ∈ G.neighbors b)
    (yb : y ∈ G.neighbors b) (xy : x ≠ y) (notB : ¬D b) (walk : PrimalPath (G := G) D x y) :
    let e := undirected (dartOf G xb)
    let d := undirected (dartOf G yb)
    ∃ L : Face G → ZMod 2, L (left G e) ≠ L (right G e) ∧
      (∀ t : Edge G, t ≠ e → t ≠ d → (¬D (src G t) ∨ ¬D (dst G t)) →
        L (left G t) = L (right G t)) := by
  classical
  let e := undirected (dartOf G xb)
  let d := undirected (dartOf G yb)
  let sig (v : Edge G) (g : Edge G) : ZMod 2 := if g = v then 1 else 0
  have ends {v} (bv : v ∈ G.neighbors b) :
      let g := undirected (dartOf G bv)
      (src G g = b ∧ dst G g = v) ∨ (src G g = v ∧ dst G g = b) := by
    dsimp only; unfold src dst; rw [edge_pair]; unfold edge; split <;> simp [dartOf]
  have ne : e ≠ d := by
    intro eq
    have eq' := (show e.val.val = edge b x from edge_pair _).symm.trans
      ((congrArg (fun t : Edge G => t.val.val) eq).trans (show d.val.val = edge b y from edge_pair _))
    unfold edge at eq'
    split at eq' <;> split at eq' <;> simp_all
  have sx {v} (bv : v ∈ G.neighbors b) (s : Fin n) : primalDiv G (sig (undirected (dartOf G bv))) s =
      (if b = s then 1 else 0) - (if v = s then 1 else 0) := by
    rw [show sig _ = _ from rfl,one_edge]
    rcases ends bv with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c] <;> split_ifs <;> decide
  obtain ⟨f,hf,bound⟩ := path_flow walk
  let total := f + sig e - sig d
  have closed : total ∈ LinearMap.ker (primalDiv G) := by
    apply LinearMap.mem_ker.mpr; funext v
    simp only [total,map_sub,map_add,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,bound,e,d,sx]; ring
  obtain ⟨L,eq⟩ := (dual_exactness (K := ZMod 2) G).ge closed
  have value (t : Edge G) := congrFun eq t
  simp only [incidence_apply,total,Pi.sub_apply,Pi.add_apply] at value
  have clean {t} (off : ¬D (src G t) ∨ ¬D (dst G t)) : f t = 0 :=
    Classical.byContradiction (fun a => off.elim (fun s => s (hf t a).1) (fun s => s (hf t a).2))
  have outside : ¬D (src G e) ∨ ¬D (dst G e) := by
    rcases ends xb with ⟨a,_⟩|⟨_,a⟩ <;> simp_all [e]
  change ∃ L : Face G → ZMod 2, L (left G e) ≠ L (right G e) ∧
    ∀ t : Edge G, t ≠ e → t ≠ d → (¬D (src G t) ∨ ¬D (dst G t)) → L (left G t) = L (right G t)
  refine ⟨L,?_,fun t a c h => sub_eq_zero.mp (by simpa [sig,a,c,clean h] using value t)⟩
  intro same
  have bad := value e
  simp [same,clean outside,sig,ne] at bad

#print axioms center_projection
#print axioms flank_potential
end HeZhang.FacialMap.Sphere.Branch222
