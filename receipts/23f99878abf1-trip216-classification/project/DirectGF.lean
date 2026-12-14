import SmallBez
import Prefix
import Total
set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 18000
open GF
set_option linter.unusedSimpArgs false
namespace Trip.Result
theorem singleSeq (a : Int) (f : S) (n : Nat) : act [a] f n = a*f n := by cases n <;> simp [act,sm,add,z,zero]
theorem emptySeq (f : S) (n : Nat) : act [] f n = 0 := rfl
namespace A485
def seq : S := fun n => (M Trip.A485.f n : Int)
def seed : P := [1, 2, 3, 5, 7, 11]
theorem read : Reads seq 0 seed := by
  simp only [seed,Reads,Nat.reduceAdd,seq,Trip.A485.m0,Trip.A485.m1,Trip.A485.m2,Trip.A485.m3,Trip.A485.m4,Trip.A485.m5,and_self] <;> decide +kernel
theorem tailEq (k : Nat) : act q seq (k+seed.length) = 0 := by
  have h := representative_law .A485
  change law .A485 (M Trip.A485.f) at h
  simp only [law] at h
  have e := h (k+6) (by omega)
  change act q seq (k+6) = 0
  simp only [q,tl,hd,emptySeq,singleSeq,seq,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero,Int.zero_mul,Int.zero_add]
  try simp only [show k+6-1=k+5 by omega,show k+6-2=k+4 by omega,show k+6-3=k+3 by omega,show k+6-4=k+2 by omega,show k+6-5=k+1 by omega,show k+6-6=k+0 by omega,Nat.add_zero] at e
  omega
theorem rational : act q seq = cf p :=
  realize p q seed seq read (by decide +kernel) (by decide) tailEq
theorem least : Minimal seq 6 := minimalIf seq rational
#print axioms least
end A485
namespace Nar
def seq : S := fun n => (M Trip.Nar.f n : Int)
def seed : P := [1, 2, 3]
theorem read : Reads seq 0 seed := by
  simp only [seed,Reads,Nat.reduceAdd,seq,Trip.Nar.m0,Trip.Nar.m1,Trip.Nar.m2,and_self] <;> decide +kernel
theorem tailEq (k : Nat) : act q seq (k+seed.length) = 0 := by
  have h := representative_law .Nar
  change law .Nar (M Trip.Nar.f) at h
  simp only [law] at h
  have e := h (k+3) (by omega)
  change act q seq (k+3) = 0
  simp only [q,tl,hd,emptySeq,singleSeq,seq,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero,Int.zero_mul,Int.zero_add]
  try simp only [show k+3-1=k+2 by omega,show k+3-2=k+1 by omega,show k+3-3=k+0 by omega,Nat.add_zero] at e
  omega
theorem rational : act q seq = cf p :=
  realize p q seed seq read (by decide +kernel) (by decide) tailEq
theorem least : Minimal seq 3 := minimalIf seq rational
#print axioms least
end Nar
namespace A487
def seq : S := fun n => (M Trip.A487.f n : Int)
def seed : P := [1, 2, 3, 4, 6, 8, 11, 17, 23, 32]
theorem read : Reads seq 0 seed := by
  simp only [seed,Reads,Nat.reduceAdd,seq,Trip.A487.m0,Trip.A487.m1,Trip.A487.m2,Trip.A487.m3,Trip.A487.m4,Trip.A487.m5,Trip.A487.m6,Trip.A487.m7,Trip.A487.m8,Trip.A487.m9,and_self] <;> decide +kernel
theorem tailEq (k : Nat) : act q seq (k+seed.length) = 0 := by
  have h := representative_law .A487
  change law .A487 (M Trip.A487.f) at h
  simp only [law] at h
  have e := h (k+10) (by omega)
  change act q seq (k+10) = 0
  simp only [q,tl,hd,emptySeq,singleSeq,seq,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero,Int.zero_mul,Int.zero_add]
  try simp only [show k+10-1=k+9 by omega,show k+10-2=k+8 by omega,show k+10-3=k+7 by omega,show k+10-4=k+6 by omega,show k+10-5=k+5 by omega,show k+10-6=k+4 by omega,show k+10-7=k+3 by omega,show k+10-8=k+2 by omega,show k+10-9=k+1 by omega,Nat.add_zero] at e
  omega
theorem rational : act q seq = cf p :=
  realize p q seed seq read (by decide +kernel) (by decide) tailEq
theorem least : Minimal seq 9 := minimalIf seq rational
#print axioms least
end A487
namespace A488
def seq : S := fun n => (M Trip.A488.f n : Int)
def seed : P := [1, 2, 3, 4, 5, 8, 11, 15, 21, 30, 41, 56, 79, 112, 153, 209, 297, 418, 571, 782, 1109, 1560, 2131, 2940, 4141, 5822, 7953, 10981, 15455, 21728, 29681, 41003, 57681, 81090, 110771, 153105, 215269, 302632, 413403, 571428, 803397, 1129438, 1542841, 2132678, 2998319, 4215120, 5757961, 7959560, 11189881, 15731042, 21489003, 29705603, 41761205, 58709048, 80198051, 110863117]
theorem m0 : seq 0 = 1 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m1 : seq 1 = 2 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m2 : seq 2 = 3 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m3 : seq 3 = 4 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m4 : seq 4 = 5 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m5 : seq 5 = 8 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m6 : seq 6 = 11 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m7 : seq 7 = 15 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m8 : seq 8 = 21 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m9 : seq 9 = 30 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m10 : seq 10 = 41 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m11 : seq 11 = 56 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m12 : seq 12 = 79 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m13 : seq 13 = 112 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m14 : seq 14 = 153 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m15 : seq 15 = 209 := by
  unfold seq
  rw [← Trip.A488.HM,Trip.A488.fast_eq];decide +kernel
theorem m16 : seq 16 = 297 := by
  unfold seq
  have h : M Trip.A488.f 16 = Trip.A488.y2 1 := Trip.A488.at2 1 (by decide)
  rw [h];decide +kernel
theorem m17 : seq 17 = 418 := by
  unfold seq
  have h : M Trip.A488.f 17 = Trip.A488.y1 3 := Trip.A488.at1 3 (by decide)
  rw [h];decide +kernel
theorem m18 : seq 18 = 571 := by
  unfold seq
  have h : M Trip.A488.f 18 = Trip.A488.y0 4 := Trip.A488.at0 4 (by decide)
  rw [h];decide +kernel
theorem m19 : seq 19 = 782 := by
  unfold seq
  have h : M Trip.A488.f 19 = Trip.A488.y6 0 := Trip.A488.at6 0 (by decide)
  rw [h];decide +kernel
theorem m20 : seq 20 = 1109 := by
  unfold seq
  have h : M Trip.A488.f 20 = Trip.A488.y3 1 := Trip.A488.at3 1 (by decide)
  rw [h];decide +kernel
theorem m21 : seq 21 = 1560 := by
  unfold seq
  have h : M Trip.A488.f 21 = Trip.A488.y1 4 := Trip.A488.at1 4 (by decide)
  rw [h];decide +kernel
theorem m22 : seq 22 = 2131 := by
  unfold seq
  have h : M Trip.A488.f 22 = Trip.A488.y0 5 := Trip.A488.at0 5 (by decide)
  rw [h];decide +kernel
theorem m23 : seq 23 = 2940 := by
  unfold seq
  have h : M Trip.A488.f 23 = Trip.A488.y4 1 := Trip.A488.at4 1 (by decide)
  rw [h];decide +kernel
theorem m24 : seq 24 = 4141 := by
  unfold seq
  have h : M Trip.A488.f 24 = Trip.A488.y2 2 := Trip.A488.at2 2 (by decide)
  rw [h];decide +kernel
theorem m25 : seq 25 = 5822 := by
  unfold seq
  have h : M Trip.A488.f 25 = Trip.A488.y1 5 := Trip.A488.at1 5 (by decide)
  rw [h];decide +kernel
theorem m26 : seq 26 = 7953 := by
  unfold seq
  have h : M Trip.A488.f 26 = Trip.A488.y0 6 := Trip.A488.at0 6 (by decide)
  rw [h];decide +kernel
theorem m27 : seq 27 = 10981 := by
  unfold seq
  have h : M Trip.A488.f 27 = Trip.A488.y5 1 := Trip.A488.at5 1 (by decide)
  rw [h];decide +kernel
theorem m28 : seq 28 = 15455 := by
  unfold seq
  have h : M Trip.A488.f 28 = Trip.A488.y3 2 := Trip.A488.at3 2 (by decide)
  rw [h];decide +kernel
theorem m29 : seq 29 = 21728 := by
  unfold seq
  have h : M Trip.A488.f 29 = Trip.A488.y1 6 := Trip.A488.at1 6 (by decide)
  rw [h];decide +kernel
theorem m30 : seq 30 = 29681 := by
  unfold seq
  have h : M Trip.A488.f 30 = Trip.A488.y0 7 := Trip.A488.at0 7 (by decide)
  rw [h];decide +kernel
theorem m31 : seq 31 = 41003 := by
  unfold seq
  have h : M Trip.A488.f 31 = Trip.A488.y6 1 := Trip.A488.at6 1 (by decide)
  rw [h];decide +kernel
theorem m32 : seq 32 = 57681 := by
  unfold seq
  have h : M Trip.A488.f 32 = Trip.A488.y2 3 := Trip.A488.at2 3 (by decide)
  rw [h];decide +kernel
theorem m33 : seq 33 = 81090 := by
  unfold seq
  have h : M Trip.A488.f 33 = Trip.A488.y1 7 := Trip.A488.at1 7 (by decide)
  rw [h];decide +kernel
theorem m34 : seq 34 = 110771 := by
  unfold seq
  have h : M Trip.A488.f 34 = Trip.A488.y0 8 := Trip.A488.at0 8 (by decide)
  rw [h];decide +kernel
theorem m35 : seq 35 = 153105 := by
  unfold seq
  have h : M Trip.A488.f 35 = Trip.A488.y4 2 := Trip.A488.at4 2 (by decide)
  rw [h];decide +kernel
theorem m36 : seq 36 = 215269 := by
  unfold seq
  have h : M Trip.A488.f 36 = Trip.A488.y3 3 := Trip.A488.at3 3 (by decide)
  rw [h];decide +kernel
theorem m37 : seq 37 = 302632 := by
  unfold seq
  have h : M Trip.A488.f 37 = Trip.A488.y1 8 := Trip.A488.at1 8 (by decide)
  rw [h];decide +kernel
theorem m38 : seq 38 = 413403 := by
  unfold seq
  have h : M Trip.A488.f 38 = Trip.A488.y0 9 := Trip.A488.at0 9 (by decide)
  rw [h];decide +kernel
theorem m39 : seq 39 = 571428 := by
  unfold seq
  have h : M Trip.A488.f 39 = Trip.A488.y5 2 := Trip.A488.at5 2 (by decide)
  rw [h];decide +kernel
theorem m40 : seq 40 = 803397 := by
  unfold seq
  have h : M Trip.A488.f 40 = Trip.A488.y2 4 := Trip.A488.at2 4 (by decide)
  rw [h];decide +kernel
theorem m41 : seq 41 = 1129438 := by
  unfold seq
  have h : M Trip.A488.f 41 = Trip.A488.y1 9 := Trip.A488.at1 9 (by decide)
  rw [h];decide +kernel
theorem m42 : seq 42 = 1542841 := by
  unfold seq
  have h : M Trip.A488.f 42 = Trip.A488.y0 10 := Trip.A488.at0 10 (by decide)
  rw [h];decide +kernel
theorem m43 : seq 43 = 2132678 := by
  unfold seq
  have h : M Trip.A488.f 43 = Trip.A488.y6 2 := Trip.A488.at6 2 (by decide)
  rw [h];decide +kernel
theorem m44 : seq 44 = 2998319 := by
  unfold seq
  have h : M Trip.A488.f 44 = Trip.A488.y3 4 := Trip.A488.at3 4 (by decide)
  rw [h];decide +kernel
theorem m45 : seq 45 = 4215120 := by
  unfold seq
  have h : M Trip.A488.f 45 = Trip.A488.y1 10 := Trip.A488.at1 10 (by decide)
  rw [h];decide +kernel
theorem m46 : seq 46 = 5757961 := by
  unfold seq
  have h : M Trip.A488.f 46 = Trip.A488.y0 11 := Trip.A488.at0 11 (by decide)
  rw [h];decide +kernel
theorem m47 : seq 47 = 7959560 := by
  unfold seq
  have h : M Trip.A488.f 47 = Trip.A488.y4 3 := Trip.A488.at4 3 (by decide)
  rw [h];decide +kernel
theorem m48 : seq 48 = 11189881 := by
  unfold seq
  have h : M Trip.A488.f 48 = Trip.A488.y2 5 := Trip.A488.at2 5 (by decide)
  rw [h];decide +kernel
theorem m49 : seq 49 = 15731042 := by
  unfold seq
  have h : M Trip.A488.f 49 = Trip.A488.y1 11 := Trip.A488.at1 11 (by decide)
  rw [h];decide +kernel
theorem m50 : seq 50 = 21489003 := by
  unfold seq
  have h : M Trip.A488.f 50 = Trip.A488.y0 12 := Trip.A488.at0 12 (by decide)
  rw [h];decide +kernel
theorem m51 : seq 51 = 29705603 := by
  unfold seq
  have h : M Trip.A488.f 51 = Trip.A488.y5 3 := Trip.A488.at5 3 (by decide)
  rw [h];decide +kernel
theorem m52 : seq 52 = 41761205 := by
  unfold seq
  have h : M Trip.A488.f 52 = Trip.A488.y3 5 := Trip.A488.at3 5 (by decide)
  rw [h];decide +kernel
theorem m53 : seq 53 = 58709048 := by
  unfold seq
  have h : M Trip.A488.f 53 = Trip.A488.y1 12 := Trip.A488.at1 12 (by decide)
  rw [h];decide +kernel
theorem m54 : seq 54 = 80198051 := by
  unfold seq
  have h : M Trip.A488.f 54 = Trip.A488.y0 13 := Trip.A488.at0 13 (by decide)
  rw [h];decide +kernel
theorem m55 : seq 55 = 110863117 := by
  unfold seq
  have h : M Trip.A488.f 55 = Trip.A488.y6 3 := Trip.A488.at6 3 (by decide)
  rw [h];decide +kernel
theorem read : Reads seq 0 seed := by
  simp only [seed,Reads,Nat.reduceAdd,m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14,m15,m16,m17,m18,m19,m20,m21,m22,m23,m24,m25,m26,m27,m28,m29,m30,m31,m32,m33,m34,m35,m36,m37,m38,m39,m40,m41,m42,m43,m44,m45,m46,m47,m48,m49,m50,m51,m52,m53,m54,m55,and_self] <;> decide +kernel
theorem tailEq (k : Nat) : act q seq (k+seed.length) = 0 := by
  have h := representative_law .A488
  change law .A488 (M Trip.A488.f) at h
  simp only [law] at h
  have e := h (k+56) (by omega)
  change act q seq (k+56) = 0
  simp only [q,tl,hd,emptySeq,singleSeq,seq,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero,Int.zero_mul,Int.zero_add]
  try simp only [show k+56-1=k+55 by omega,show k+56-2=k+54 by omega,show k+56-3=k+53 by omega,show k+56-4=k+52 by omega,show k+56-5=k+51 by omega,show k+56-6=k+50 by omega,show k+56-7=k+49 by omega,show k+56-8=k+48 by omega,show k+56-9=k+47 by omega,show k+56-10=k+46 by omega,show k+56-11=k+45 by omega,show k+56-12=k+44 by omega,show k+56-13=k+43 by omega,show k+56-14=k+42 by omega,show k+56-15=k+41 by omega,show k+56-16=k+40 by omega,show k+56-17=k+39 by omega,show k+56-18=k+38 by omega,show k+56-19=k+37 by omega,show k+56-20=k+36 by omega,show k+56-21=k+35 by omega,show k+56-22=k+34 by omega,show k+56-23=k+33 by omega,show k+56-24=k+32 by omega,show k+56-25=k+31 by omega,show k+56-26=k+30 by omega,show k+56-27=k+29 by omega,show k+56-28=k+28 by omega,show k+56-29=k+27 by omega,show k+56-30=k+26 by omega,show k+56-31=k+25 by omega,show k+56-32=k+24 by omega,show k+56-33=k+23 by omega,show k+56-34=k+22 by omega,show k+56-35=k+21 by omega,show k+56-36=k+20 by omega,show k+56-37=k+19 by omega,show k+56-38=k+18 by omega,show k+56-39=k+17 by omega,show k+56-40=k+16 by omega,Nat.add_zero] at e
  omega
theorem rational : act q seq = cf p :=
  realize p q seed seq read (by decide +kernel) (by decide) tailEq
theorem least : Minimal seq 40 := minimalIf seq rational
#print axioms least
end A488
namespace Pad
def seq : S := fun n => (M Trip.PadA.f n : Int)
def seed : P := [1, 2, 2]
theorem read : Reads seq 0 seed := by
  simp only [seed,Reads,Nat.reduceAdd,seq,Trip.PadA.m0,Trip.PadA.m1,Trip.PadA.m2,and_self] <;> decide +kernel
theorem tailEq (k : Nat) : act q seq (k+seed.length) = 0 := by
  have h := representative_law .Pad
  change law .Pad (M Trip.PadA.f) at h
  simp only [law] at h
  have e := h (k+3) (by omega)
  change act q seq (k+3) = 0
  simp only [q,tl,hd,emptySeq,singleSeq,seq,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero,Int.zero_mul,Int.zero_add]
  try simp only [show k+3-1=k+2 by omega,show k+3-2=k+1 by omega,show k+3-3=k+0 by omega,Nat.add_zero] at e
  omega
theorem rational : act q seq = cf p :=
  realize p q seed seq read (by decide +kernel) (by decide) tailEq
theorem least : Minimal seq 3 := minimalIf seq rational
#print axioms least
end Pad
namespace Fib
def seq : S := fun n => (M Trip.Fib.f n : Int)
def seed : P := [1, 2]
theorem read : Reads seq 0 seed := by
  simp only [seed,Reads,Nat.reduceAdd,seq,Trip.Fib.m0,Trip.Fib.m1,and_self] <;> decide +kernel
theorem tailEq (k : Nat) : act q seq (k+seed.length) = 0 := by
  have h := representative_law .Fib
  change law .Fib (M Trip.Fib.f) at h
  simp only [law] at h
  have e := h k
  change act q seq (k+2) = 0
  simp only [q,tl,hd,emptySeq,singleSeq,seq,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero,Int.zero_mul,Int.zero_add]
  try simp only [show k+2-1=k+1 by omega,show k+2-2=k+0 by omega,Nat.add_zero] at e
  omega
theorem rational : act q seq = cf p :=
  realize p q seed seq read (by decide +kernel) (by decide) tailEq
theorem least : Minimal seq 2 := minimalIf seq rational
#print axioms least
end Fib
namespace A489
def seq : S := fun n => (M Trip.A489.f n : Int)
def seed : P := [1, 2, 3, 4, 5, 7, 10, 13, 18, 25, 34, 46, 64, 85]
theorem read : Reads seq 0 seed := by
  simp only [seed,Reads,Nat.reduceAdd,seq,Trip.A489.m0,Trip.A489.m1,Trip.A489.m2,Trip.A489.m3,Trip.A489.m4,Trip.A489.m5,Trip.A489.m6,Trip.A489.m7,Trip.A489.m8,Trip.A489.m9,Trip.A489.m10,Trip.A489.m11,Trip.A489.m12,Trip.A489.m13,and_self] <;> decide +kernel
theorem tailEq (k : Nat) : act q seq (k+seed.length) = 0 := by
  have h := representative_law .A489
  change law .A489 (M Trip.A489.f) at h
  simp only [law] at h
  have e := h (k+14) (by omega)
  change act q seq (k+14) = 0
  simp only [q,tl,hd,emptySeq,singleSeq,seq,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero,Int.zero_mul,Int.zero_add]
  try simp only [show k+14-1=k+13 by omega,show k+14-2=k+12 by omega,show k+14-3=k+11 by omega,show k+14-4=k+10 by omega,show k+14-5=k+9 by omega,show k+14-6=k+8 by omega,show k+14-7=k+7 by omega,show k+14-8=k+6 by omega,show k+14-9=k+5 by omega,Nat.add_zero] at e
  omega
theorem rational : act q seq = cf p :=
  realize p q seed seq read (by decide +kernel) (by decide) tailEq
theorem least : Minimal seq 9 := minimalIf seq rational
#print axioms least
end A489
end Trip.Result
