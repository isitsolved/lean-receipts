import Std
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
-- Positive and negative bit sets. Bit 4*i+j denotes pigeon i in hole j.
abbrev Clause := Nat × Nat
abbrev Cert := Nat × List (Nat × Clause)
def ax : List Clause := [(15,0),(240,0),(3840,0),(61440,0),(983040,0),(0,17),(0,34),(0,68),(0,136),(0,257),(0,514),(0,1028),(0,2056),(0,4097),(0,8194),(0,16388),(0,32776),(0,65537),(0,131074),(0,262148),(0,524296),(0,272),(0,544),(0,1088),(0,2176),(0,4112),(0,8224),(0,16448),(0,32896),(0,65552),(0,131104),(0,262208),(0,524416),(0,4352),(0,8704),(0,17408),(0,34816),(0,65792),(0,131584),(0,263168),(0,526336),(0,69632),(0,139264),(0,278528),(0,557056)]
def pool : List (Nat × Clause) := [(1,(32,1025)),(2,(0,8193)),(3,(0,131073)),(4,(16384,1)),(5,(0,1)),(6,(16,1026)),(7,(0,4098)),(8,(0,65538)),(9,(16384,2)),(10,(0,2)),(11,(16,516)),(12,(0,4100)),(13,(0,65540)),(14,(8192,4)),(15,(0,4)),(16,(16,520)),(17,(0,4104)),(18,(0,65544)),(19,(8192,8))]
def certs : List Cert := [(1,[(2,(8193,201526)),(3,(131073,78654)),(4,(1,86294)),(5,(1,69910)),(0,(0,6))]),(2,[(4,(1,217366)),(5,(1,200982)),(0,(0,6))]),(3,[(4,(32769,620958)),(5,(1,78110)),(0,(0,6))]),(4,[(5,(1,209182)),(0,(0,6))]),(5,[(0,(0,6))]),(6,[(7,(4098,205629)),(8,(65538,144189)),(9,(2,156205)),(10,(2,139821)),(0,(0,5))]),(7,[(9,(2,221741)),(10,(2,205357)),(0,(0,5))]),(8,[(9,(32770,686765)),(10,(2,143917)),(0,(0,5))]),(9,[(10,(2,209453)),(0,(0,5))]),(10,[(0,(0,5))]),(11,[(12,(4100,345435)),(13,(65540,283995)),(14,(4,287819)),(15,(4,279619)),(0,(0,3))]),(12,[(14,(4,353355)),(15,(4,345155)),(0,(0,3))]),(13,[(14,(32772,818379)),(15,(4,283715)),(0,(0,3))]),(14,[(15,(4,349251)),(0,(0,3))]),(15,[(0,(0,3))]),(16,[(17,(4104,625047)),(18,(65544,563607)),(19,(8,567431)),(0,(8,559239))]),(17,[(19,(8,632967)),(0,(8,624775))]),(18,[(19,(16392,834759)),(0,(8,563335))]),(19,[(0,(8,628871))])]

def closed (w c : Clause) : Bool :=
  let u := (c.1 ||| c.2) ^^^ ((c.1 ||| c.2) &&& (w.1 ||| w.2))
  ((w.1 &&& c.1) ||| (w.2 &&& c.2)) != 0 || (u &&& (u-1)) != 0
def blocks (db : List Clause) (c w : Clause) : Bool :=
  (w.1 &&& w.2) == 0 && (c.1 &&& w.2) == c.1 && (c.2 &&& w.1) == c.2 &&
    db.all (closed w)
def RUP (db : List Clause) (c : Clause) : Prop := ∀ w, blocks db c w ≠ true
def allowed (i : Nat) := pool.filter (fun a => a.1 != i)
def cap (r : Cert) := ax ++ (((allowed r.1).filter
  (fun a => !(r.2.any (fun b => b.1 == a.1)))).map Prod.snd)
def hasBlock (r : Cert) (c : Clause) := r.2.any (fun b => blocks (cap r) c b.2)
def valid (r : Cert) : Bool :=
  hasBlock r (0,0) && (allowed r.1).all (fun a => (cap r).contains a.2 || hasBlock r a.2)
inductive Reach (i : Nat) : List Clause → Prop
| start : Reach i ax
| add {db : List Clause} {a : Nat × Clause} : Reach i db → a ∈ allowed i →
    RUP db a.2 → Reach i (a.2 :: db)
theorem obstruct {db : List Clause} {r : Cert} {c : Clause}
    (sub : ∀ x ∈ db, x ∈ cap r) (b : hasBlock r c = true) : ¬ RUP db c := by
  obtain ⟨w, _, h⟩ := List.any_eq_true.mp b
  intro hr
  apply hr w.2
  simp only [blocks, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun x hx => h.2 x (sub x hx)⟩
theorem trapped {r : Cert} (ok : valid r = true) {db : List Clause}
    (run : Reach r.1 db) : ∀ x ∈ db, x ∈ cap r := by
  induction run with
  | start => exact fun x hx => List.mem_append_left _ hx
  | @add db a _ ha hr ih =>
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · subst x
      simp only [valid, Bool.and_eq_true] at ok
      have e := List.all_eq_true.mp ok.2 a ha
      simp only [Bool.or_eq_true] at e
      rcases e with v | v
      · simpa using v
      · exact False.elim (obstruct ih v hr)
    · exact ih x h
theorem verified : certs.all valid = true := by decide +kernel
theorem coverage : (List.range 19).all (fun j => certs.any (fun r => r.1 == j+1)) = true := by decide +kernel
theorem no_refutation_omitting (j : Nat) (hj : j < 19) {db : List Clause}
    (h : Reach (j+1) db) : ¬ RUP db (0,0) := by
  obtain ⟨r, hr, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp coverage j (List.mem_range.mpr hj))
  have e : r.1 = j+1 := by simpa using he
  rw [← e] at h
  have ok := List.all_eq_true.mp verified r hr
  have t := trapped ok h
  simp only [valid, Bool.and_eq_true] at ok
  exact obstruct t ok.1
#print axioms no_refutation_omitting

