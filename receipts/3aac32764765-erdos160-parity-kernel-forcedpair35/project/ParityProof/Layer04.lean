import ParityProof.PaletteCore
namespace ParityPalettes
theorem extend_append (n : Nat) (a b : List Nat) : extend n (a++b) = extend n a ++ extend n b := by
  simp [extend]
def pool04 : List Nat := seed
theorem exact04 : layer 0 = pool04 := rfl
end ParityPalettes
