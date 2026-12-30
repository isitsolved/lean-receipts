import RThreeBound

namespace BinaryHan.Three
open BinaryHan.Scalar
noncomputable section

private theorem expand3 (u v r : Point) :
    let k := jump 1 2 u.w r.w r.x
    let M := 2+k
    let L := u.w-k*r.x
    advance 1 2 2 u v r = (⟨M,(u.x+L)/M⟩,oddPoint 1 2 2 u.x v.w M (u.x+L)) := by
  have h (k : ℝ) : 2+u.x-1*(2-u.w)-k*r.x = u.x+(u.w-k*r.x) := by ring
  dsimp only [advance]
  rw [h]

private theorem cert0 : Tests 1103 2724 18403 21978 15667 22887 1262 1756 1262 1756 (-824) 681 := by
  constructor <;> decide

set_option maxHeartbeats 900000 in
theorem case0 (u v r : Point)
    (hu : Tile 1679 2198 1103 2724 u)
    (hv : Tile 1262 1756 (-824) 681 v)
    (hr : Tile 1363 1755 (-472) 711 r) :
    Tile 1679 2198 1103 2724 (advance 1 2 2 u v r).1 ∧
    Tile 1262 1756 (-824) 681 (advance 1 2 2 u v r).2 := by
  let k := jump 1 2 u.w r.w r.x
  let M := 2+k
  let L := u.w-k*r.x
  have h : Interval 18403 21978 M ∧ Interval 15667 22887 L := by
    apply limits hu.1 hr.1 hr.2 ((711/1000)^2)
      (grid (2*18403)) (grid (2*21978)) (grid (2*15667)) (grid (2*22887))
    all_goals norm_num [tilt,rate,grid,milli]
  rw [expand3]
  constructor
  · apply evenOut hu.2 h.1 h.2
    all_goals norm_num [grid,milli]
  · apply oddOut hu.2 hv.1 h.1 h.2 cert0
    all_goals norm_num [grid,milli]

private theorem cert1 : Tests (-824) 681 20910 23690 10580 18605 2091 2369 1363 1755 (-472) 711 := by
  constructor <;> decide

set_option maxHeartbeats 900000 in
theorem case1 (u v r : Point)
    (hu : Tile 1262 1756 (-824) 681 u)
    (hv : Tile 2091 2369 98 1230 v)
    (hr : Tile 1262 1756 (-824) 681 r) :
    Tile 2091 2369 98 1230 (advance 1 2 2 u v r).1 ∧
    Tile 1363 1755 (-472) 711 (advance 1 2 2 u v r).2 := by
  let k := jump 1 2 u.w r.w r.x
  let M := 2+k
  let L := u.w-k*r.x
  have h : Interval 20910 23690 M ∧ Interval 10580 18605 L := by
    apply limits hu.1 hr.1 hr.2 ((824/1000)^2)
      (grid (2*20910)) (grid (2*23690)) (grid (2*10580)) (grid (2*18605))
    all_goals norm_num [tilt,rate,grid,milli]
  rw [expand3]
  constructor
  · apply evenOut hu.2 h.1 h.2
    all_goals norm_num [grid,milli]
  · apply oddOut hu.2 hv.1 h.1 h.2 cert1
    all_goals norm_num [grid,milli]

private theorem cert2 : Tests 98 1230 16793 19568 20613 25510 1363 1755 1262 1756 (-824) 681 := by
  constructor <;> decide

set_option maxHeartbeats 900000 in
theorem case2 (u v r : Point)
    (hu : Tile 2091 2369 98 1230 u)
    (hv : Tile 1363 1755 (-472) 711 v)
    (hr : Tile 1363 1755 (-472) 711 r) :
    Tile 1679 2198 1103 2724 (advance 1 2 2 u v r).1 ∧
    Tile 1262 1756 (-824) 681 (advance 1 2 2 u v r).2 := by
  let k := jump 1 2 u.w r.w r.x
  let M := 2+k
  let L := u.w-k*r.x
  have h : Interval 16793 19568 M ∧ Interval 20613 25510 L := by
    apply limits hu.1 hr.1 hr.2 ((711/1000)^2)
      (grid (2*16793)) (grid (2*19568)) (grid (2*20613)) (grid (2*25510))
    all_goals norm_num [tilt,rate,grid,milli]
  rw [expand3]
  constructor
  · apply evenOut hu.2 h.1 h.2
    all_goals norm_num [grid,milli]
  · apply oddOut hu.2 hv.1 h.1 h.2 cert2
    all_goals norm_num [grid,milli]

private theorem cert3 : Tests (-472) 711 20914 23440 11728 18598 1679 2198 1363 1755 (-472) 711 := by
  constructor <;> decide

set_option maxHeartbeats 900000 in
theorem case3 (u v r : Point)
    (hu : Tile 1363 1755 (-472) 711 u)
    (hv : Tile 1679 2198 1103 2724 v)
    (hr : Tile 1262 1756 (-824) 681 r) :
    Tile 2091 2369 98 1230 (advance 1 2 2 u v r).1 ∧
    Tile 1363 1755 (-472) 711 (advance 1 2 2 u v r).2 := by
  let k := jump 1 2 u.w r.w r.x
  let M := 2+k
  let L := u.w-k*r.x
  have h : Interval 20914 23440 M ∧ Interval 11728 18598 L := by
    apply limits hu.1 hr.1 hr.2 ((824/1000)^2)
      (grid (2*20914)) (grid (2*23440)) (grid (2*11728)) (grid (2*18598))
    all_goals norm_num [tilt,rate,grid,milli]
  rw [expand3]
  constructor
  · apply evenOut hu.2 h.1 h.2
    all_goals norm_num [grid,milli]
  · apply oddOut hu.2 hv.1 h.1 h.2 cert3
    all_goals norm_num [grid,milli]

end
end BinaryHan.Three
