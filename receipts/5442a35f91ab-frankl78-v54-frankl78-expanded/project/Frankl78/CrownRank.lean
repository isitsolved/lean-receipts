import Frankl78.CrownOrdinary
namespace Frankl78
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 3000000
/-- A member of the minimal-rank left star is disjoint from a fixed minimal
right member when their ranks add to n-1. Its union with the right member
omits exactly one coordinate, and that coordinate determines it. We count
by injection into the family of singleton omissions (not by sampling). -/
theorem crown_minima_count {U : Finset α} {P : Family α} {D : Finset α}
    {p : ℕ} (hD : D ⊆ U) (hsize : p+D.card+1=U.card)
    (hsub : ∀ A∈P, A ⊆ U)
    (hcross : ∀ A∈P, U.card ≤ (A∪D).card+1) :
    (P.filter (fun A => A.card=p)).card ≤ (U\D).card := by
  classical
  let E := P.filter (fun A => A.card=p)
  have hone : ∀ A∈E, (U\(A∪D)).card=1 := by
    intro A hA
    have ha := Finset.mem_filter.mp hA
    have hs : A∪D ⊆ U := Finset.union_subset (hsub A ha.1) hD
    have hi := Finset.card_union_add_card_inter A D
    have hc := Finset.card_sdiff_add_card_eq_card hs
    have hb := hcross A ha.1
    omega
  obtain ⟨default,hdefault⟩ := Finset.card_pos.mp (show 0<U.card by omega)
  have hchoose : ∀ A : Finset α, ∃ x : α, A∈E → U\(A∪D)={x} := by
    intro A
    by_cases hA : A∈E
    · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (hone A hA)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨default,fun ha=>False.elim (hA ha)⟩
  let f : Finset α → α := fun A => Classical.choose (hchoose A)
  have hf : ∀ A∈E, U\(A∪D)={f A} := fun A hA=>Classical.choose_spec (hchoose A) hA
  change E.card ≤ (U\D).card
  apply Finset.card_le_card_of_injOn f
  · intro A hA
    have hm : f A∈U\(A∪D) := by rw [hf A hA]; simp
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hm).1,
      fun hd => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union.mpr (Or.inr hd))⟩
  · intro A hA B hB he
    have ha := Finset.mem_filter.mp hA
    have hb := Finset.mem_filter.mp hB
    have hdA : (A∩D).card=0 := by
      have hc := Finset.card_union_add_card_inter A D
      have hh := hcross A ha.1
      omega
    have hdB : (B∩D).card=0 := by
      have hc := Finset.card_union_add_card_inter B D
      have hh := hcross B hb.1
      omega
    have hu : U\(A∪D)=U\(B∪D) := by rw [hf A hA,hf B hB,he]
    have hAd : ∀ x∈A, x∉D := by
      intro x hx hd
      have hm : x∈A∩D := Finset.mem_inter.mpr ⟨hx,hd⟩
      have hpos := Finset.card_pos.mpr ⟨x,hm⟩
      omega
    have hBd : ∀ x∈B, x∉D := by
      intro x hx hd
      have hm : x∈B∩D := Finset.mem_inter.mpr ⟨hx,hd⟩
      have hpos := Finset.card_pos.mpr ⟨x,hm⟩
      omega
    ext x
    constructor
    · intro hx
      by_contra hn
      have hm : x∈U\(B∪D) := Finset.mem_sdiff.mpr ⟨hsub A ha.1 hx,by simp [hn,hAd x hx]⟩
      rw [←hu] at hm
      exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_union.mpr (Or.inl hx))
    · intro hx
      by_contra hn
      have hm : x∈U\(A∪D) := Finset.mem_sdiff.mpr ⟨hsub B hb.1 hx,by simp [hn,hBd x hx]⟩
      rw [hu] at hm
      exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_union.mpr (Or.inl hx))

/-- A simpler physical-rank bound than the general matching-star bound in
v21 §10.1. It only requires ordinary crown geometry, no joint member,
and the actual size ordering a ≤ b. -/
theorem ordinary_star_rank_floor {U : Finset α} {P Q : Family α}
    (hp : P.Nonempty) (hq : Q.Nonempty)
    (hsubP : ∀ A∈P, A⊆U) (hsubQ : ∀ B∈Q, B⊆U)
    (hsmallP : ∀ A∈P, 3≤A.card) (hsmallQ : ∀ B∈Q, 3≤B.card)
    (hcross : ∀ A∈P, ∀ B∈Q, U.card≤(A∪B).card+1)
    (hab : P.card≤Q.card) (hb : U.card+1≤Q.card) :
    (U.card-3)*P.card+3*Q.card ≤ crownRankSum P+crownRankSum Q := by
  classical
  obtain ⟨C,hC,hminC⟩ := exists_min_rank P hp
  obtain ⟨D,hD,hminD⟩ := exists_min_rank Q hq
  let n := U.card
  let p := C.card
  let q := D.card
  let a := P.card
  let b := Q.card
  have hp3 : 3≤p := hsmallP C hC
  have hq3 : 3≤q := hsmallQ D hD
  have hsum : n≤p+q+1 := by
    have h := hcross C hC D hD
    have hi := Finset.card_union_add_card_inter C D
    dsimp [n,p,q]; omega
  have hPa : p*a ≤ crownRankSum P := crown_rank_sum_ge hminC
  have hQb : q*b ≤ crownRankSum Q := crown_rank_sum_ge hminD
  change (n-3)*a+3*b ≤ crownRankSum P+crownRankSum Q
  have hab' : a≤b := hab
  have hb' : n+1≤b := hb
  by_cases hbig : n≤p+q
  · have hlin : n-3≤p+(q-3) := by omega
    have hmul := Nat.mul_le_mul_right a hlin
    have hmul2 := Nat.mul_le_mul_left (q-3) hab'
    have hqeq : q=3+(q-3) := by omega
    rw [Nat.add_mul] at hmul
    rw [hqeq,Nat.add_mul] at hQb
    omega
  · have he : p+q+1=n := by omega
    have hcntP := crown_minima_count (P:=P) (p:=p) (hsubQ D hD) he hsubP
      (fun A hA=>hcross A hA D hD)
    have he' : q+C.card+1=U.card := by change q+p+1=n; omega
    have hcntQ := crown_minima_count (P:=Q) (p:=q) (hsubP C hC) he' hsubQ
      (fun B hB=>by rw [Finset.union_comm]; exact hcross C hC B hB)
    have hcP := Finset.card_sdiff_add_card_eq_card (hsubQ D hD)
    have hcQ := Finset.card_sdiff_add_card_eq_card (hsubP C hC)
    have hlimP := crown_rank_sum_minima hminC
    have hlimQ := crown_rank_sum_minima hminD
    change (p+1)*a≤crownRankSum P+(P.filter (fun T=>T.card=p)).card at hlimP
    change (q+1)*b≤crownRankSum Q+(Q.filter (fun T=>T.card=q)).card at hlimQ
    rw [Nat.add_mul,Nat.one_mul] at hlimP hlimQ
    have hlin : n-4≤p+(q-3) := by omega
    have hmul := Nat.mul_le_mul_right a hlin
    have hmul2 := Nat.mul_le_mul_left (q-3) hab'
    have hqeq : q=3+(q-3) := by omega
    rw [Nat.add_mul] at hmul
    have hqm : q*b=3*b+(q-3)*b := by
      calc
        q*b = (3+(q-3))*b := congrArg (fun u : ℕ=>u*b) hqeq
        _ = _ := Nat.add_mul _ _ _
    rw [hqm] at hlimQ
    have hnd : 4≤n := by omega
    have heq : (n-3)*a=(n-4)*a+a := by
      have h : n-3=n-4+1 := by omega
      rw [h,Nat.add_mul,Nat.one_mul]
    change (U\D).card+q=n at hcP
    change (U\C).card+p=n at hcQ
    rw [heq]
    omega

/-- Pure linear arithmetic after the bounded ground size is split.
Checked using kernel reduction and arithmetic. -/
theorem ordinary_zero_rank_contradiction {k n h w a b B I : ℕ}
    (H : CrownScalar k 0 n 0 h 0 w a b B) (hspan : k≤h+4)
    (hcap : I+(k-h)+(k-w)≤n*(k-n))
    (hlow : (n-3)*a+3*b+3*(B-1)≤I) : False := by
  rcases H with ⟨hk,hj,hn,hh,hw,hk',hr,hg,ha,hb,hB⟩
  have hn16 : n≤16 := by omega
  interval_cases n <;> omega

#print axioms ordinary_star_rank_floor
#print axioms ordinary_zero_rank_contradiction
end Frankl78
