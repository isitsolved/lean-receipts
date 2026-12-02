import DeletionWitnesses

namespace RowObstructions
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def local26 : List Entry := [(22119109524198253398973960732457481625170120585054394580769622102704224,1),
(446675643523978420543283879004830606944949456200812138266364209740899,1),
(561593498861614422291828302194134857027117208397393175207495072175172,1),
(20773844481830405091264355666148445856000601937061162661873497728463515,1),
(15432893265523189294922437047731568390094284139403457083761105071506752,1),
(13221331840253313389769946799648776152526042950059348377418153637807488,1),
(446675643523978420543283879004830606944949457711969412784650678123619,1),
(10805252483235926033791623816546637916077913142734013916721391518155698,1)]
theorem local26Mass : mass local26 = 8 := by decide +kernel
theorem local26Loads : allRows.all (fun r => decide (load local26 r ≤ if missesSite r 26 then 0 else 1)) = true := by decide +kernel

def local51 : List Entry := [(1779612506026692402845796831142402528786057575376783804998022167847582,1),
(12175605119250364717362036881058461008837207067478881795424774332916744,1),
(13875755175563601802490307126982488922630715872954032846861212337972872,1),
(11764130184115284469817291514104949090819307202283704943921409643353158,1),
(283121458900373002533019521129110082482246295294205791017817193079708,1),
(337357237587129824161383270568235690243036436450554925086470064591731,1),
(12175605119250364717362093970966169247232449398917659775230229642781704,1),
(9820387799192628386902109662921356270979955354245557036882177044846091,1)]
theorem local51Mass : mass local51 = 8 := by decide +kernel
theorem local51Loads : allRows.all (fun r => decide (load local51 r ≤ if missesSite r 51 then 0 else 1)) = true := by decide +kernel

theorem sevenAtLowDegree (p : Nat) (pack : List Entry) (S : Finset Row)
    (valid : ∀ r ∈ S, r ∈ allRows) (m : mass pack = 8)
    (cap : allRows.all (fun r => decide (load pack r ≤ if missesSite r p then 0 else 1)) = true)
    (degree : (S.filter (fun r => missesSite r p = false)).card ≤ 7) :
    ∃ f : Nat → Fin 7, ∀ r ∈ S, 3 ≤ ({f r.1, f (r.1+r.2), f (r.1+2*r.2), f (r.1+3*r.2)} : Finset (Fin 7)).card := by
  by_contra! h
  have covered : ∀ e ∈ pack, ∃ r ∈ S, bad e.1 r = true := by
    intro e _
    obtain ⟨r, hr, hh⟩ := h (colour e.1)
    exact ⟨r,hr,(badFour_iff ..).2 (by omega)⟩
  have cap' : ∀ r ∈ S, load pack r ≤ if missesSite r p = false then 1 else 0 := by
    intro r hr
    have H := of_decide_eq_true ((List.all_eq_true.mp cap) r (valid r hr))
    cases he : missesSite r p <;> simpa [he] using H
  have H := (mass_le_of_all_fail pack S covered).trans (Finset.sum_le_sum cap')
  rw [m] at H
  have count_bound : 8 ≤ (S.filter (fun r => missesSite r p = false)).card := by simpa using H
  omega

theorem sevenOnSevenIncidentRows (p : Nat) (which : p=26 ∨ p=51) (S : Finset Row)
    (valid : ∀ r ∈ S, r ∈ allRows) (degree : (S.filter (fun r => missesSite r p = false)).card ≤ 7) :
    ∃ f : Nat → Fin 7, ∀ r ∈ S, 3 ≤ ({f r.1, f (r.1+r.2), f (r.1+2*r.2), f (r.1+3*r.2)} : Finset (Fin 7)).card := by
  rcases which with rfl | rfl
  · exact sevenAtLowDegree 26 local26 S valid local26Mass local26Loads degree
  · exact sevenAtLowDegree 51 local51 S valid local51Mass local51Loads degree

end RowObstructions
