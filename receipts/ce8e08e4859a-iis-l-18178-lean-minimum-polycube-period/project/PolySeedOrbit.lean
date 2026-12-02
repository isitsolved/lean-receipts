import PolyBasic

namespace CubeCells.Seeds

def pt (x y z : ℚ) : Pt := ![x,y,z]

private def perms : Finset (Equiv.Perm (Fin 3)) :=
  let a := Equiv.swap (0:Fin 3) 1
  let b := Equiv.swap (1:Fin 3) 2
  {Equiv.refl _, a, b, Equiv.swap 0 2, a.trans b, b.trans a}

private theorem perms_all : perms = .univ := by
  apply Finset.eq_univ_of_card
  rw [Fintype.card_perm,Fintype.card_fin]
  decide

private def flips : Finset (Fin 3 → Bool) :=
  {![false,false,false],![false,false,true],![false,true,false],![false,true,true],
   ![true,false,false],![true,false,true],![true,true,false],![true,true,true]}

private theorem flips_all : flips = .univ := by
  apply Finset.eq_univ_of_card
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  decide

def images (x : Pt) : Finset Pt := (perms ×ˢ flips).image (fun g => act g x)

theorem images_orbit (x : Pt) : images x = orbit x := by
  simp [images,perms_all,flips_all,orbit,Finset.univ_product_univ]

theorem images_nonempty (x : Pt) : (images x).Nonempty := by
  rw [images_orbit]; exact ⟨x,self_mem_orbit x⟩

example : (images (pt 1 0 0)).card=6 := by decide +kernel
end CubeCells.Seeds
