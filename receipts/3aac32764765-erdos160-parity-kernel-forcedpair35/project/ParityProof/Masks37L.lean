import ParityProof.Masks37LG384
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
def complete37L : List (Nat) := masks37L_0 ++ masks37L_12 ++ masks37L_24 ++ masks37L_36 ++ masks37L_48 ++ masks37L_60 ++ masks37L_72 ++ masks37L_84 ++ masks37L_96 ++ masks37L_108 ++ masks37L_120 ++ masks37L_132 ++ masks37L_144 ++ masks37L_156 ++ masks37L_168 ++ masks37L_180 ++ masks37L_192 ++ masks37L_204 ++ masks37L_216 ++ masks37L_228 ++ masks37L_240 ++ masks37L_252 ++ masks37L_264 ++ masks37L_276 ++ masks37L_288 ++ masks37L_300 ++ masks37L_312 ++ masks37L_324 ++ masks37L_336 ++ masks37L_348 ++ masks37L_360 ++ masks37L_372 ++ masks37L_384 ++ masks37L_396 ++ masks37L_408 ++ masks37L_420 ++ []
theorem mapped37L : (layer 15).map (fun w => eqMask 37 w false) = complete37L := by
  rw [exact19]
  have h : pool19 = words37L_0 ++ words37L_12 ++ words37L_24 ++ words37L_36 ++ words37L_48 ++ words37L_60 ++ words37L_72 ++ words37L_84 ++ words37L_96 ++ words37L_108 ++ words37L_120 ++ words37L_132 ++ words37L_144 ++ words37L_156 ++ words37L_168 ++ words37L_180 ++ words37L_192 ++ words37L_204 ++ words37L_216 ++ words37L_228 ++ words37L_240 ++ words37L_252 ++ words37L_264 ++ words37L_276 ++ words37L_288 ++ words37L_300 ++ words37L_312 ++ words37L_324 ++ words37L_336 ++ words37L_348 ++ words37L_360 ++ words37L_372 ++ words37L_384 ++ words37L_396 ++ words37L_408 ++ words37L_420 ++ [] := by rfl
  rw [h]
  simp only [List.map_append,cert37L_0,cert37L_12,cert37L_24,cert37L_36,cert37L_48,cert37L_60,cert37L_72,cert37L_84,cert37L_96,cert37L_108,cert37L_120,cert37L_132,cert37L_144,cert37L_156,cert37L_168,cert37L_180,cert37L_192,cert37L_204,cert37L_216,cert37L_228,cert37L_240,cert37L_252,cert37L_264,cert37L_276,cert37L_288,cert37L_300,cert37L_312,cert37L_324,cert37L_336,cert37L_348,cert37L_360,cert37L_372,cert37L_384,cert37L_396,cert37L_408,cert37L_420,complete37L,List.map_nil]
end ParityPalettes
