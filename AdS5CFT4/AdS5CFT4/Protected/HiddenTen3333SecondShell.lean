import AdS5CFT4.Protected.HiddenTen3333LocalLog
/-! The second real 3333 singlet logarithmic shell (s=8), before
subtracting any twist-six descendants. The original same-charge
Mellin vertices are retained; a strictly separating vertical
line has genuine integer positive Γ arguments. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.ThreeRow
open Complex MeasureTheory Filter Set
open scoped Topology
open AdS5CFT4.SUSY.BetaContour AdS5CFT4.SUSY.Hahn AdS5CFT4.SUSY.StrongIntegrated
open AdS5CFT4.Perturbative.Sphere
open AdS4CFT3.MellinContactDoubleFourier

def line8(y:ℝ):ℂ:=2*freq y
def base8(y:ℝ):ℂ:=(pair 3 3 y)^2
def core8(y:ℝ):ℂ:=pair 3 3 y*pair 2 2 y
def lowerB8(y:ℝ):ℂ:=pair 3 3 y*pair 2 1 y
def lowerC8(y:ℝ):ℂ:=pair 3 3 y*pair 1 2 y

theorem actual_second_gamma(y:ℝ):
 Gamma (3-line8 y/2)^2*Gamma ((8+line8 y-2)/2)^2=base8 y:=by
 unfold base8 line8 pair
 rw [show 3-2*freq y/2=3-freq y by ring,show (8+2*freq y-2)/2=3+freq y by ring]
 norm_num;ring

lemma rational_A8(y:ℝ):A 8 (line8 y)=1/(24*(2+freq y)*(2-freq y)):=by
 unfold A u line8;congr 1;ring
lemma rational_B8(y:ℝ):B 8 (line8 y)=1/(16*(2+freq y)*(1-freq y)):=by
 unfold B u line8;congr 1;ring
lemma rational_C8(y:ℝ):ampC 8 (line8 y)=1/(16*(1+freq y)*(2-freq y)):=by
 unfold ampC u line8;congr 1;ring

lemma pair_shift22(y:ℝ):pair 3 3 y=(2+freq y)*(2-freq y)*pair 2 2 y:=by
 have E:=shift_pair (a:=2) (b:=2) (by norm_num) (by norm_num) y
 norm_num at E
 exact E

theorem second_measured_A(y:ℝ):base8 y*A 8 (line8 y)=core8 y/24:=by
 rw [rational_A8]
 unfold base8 core8
 rw [pow_two];nth_rw 2 [pair_shift22 y]
 exact cancel_pair _ _ _ _ _ (plus_ne 2 (by norm_num) y) (minus_ne 2 (by norm_num) y) (by norm_num)

theorem second_measured_B(y:ℝ):base8 y*B 8 (line8 y)=(core8 y+lowerB8 y)/16:=by
 rw [rational_B8]
 unfold base8 core8 lowerB8
 have F:=shifted (a:=2) (b:=1) (by norm_num) (by norm_num) y
 norm_num at F
 have G:pair 3 3 y=(2+freq y)*(1-freq y)*(pair 2 2 y+pair 2 1 y):=by
  rw [pair_shift22]
  linear_combination (2+freq y)*F.2
 rw [pow_two];nth_rw 2 [G]
 exact cancel_pair_add _ _ _ _ _ _ (plus_ne 2 (by norm_num) y) (minus_ne 1 (by norm_num) y) (by norm_num)
theorem second_measured_C(y:ℝ):base8 y*ampC 8 (line8 y)=(core8 y+lowerC8 y)/16:=by
 rw [rational_C8]
 unfold base8 core8 lowerC8
 have F:=shifted (a:=1) (b:=2) (by norm_num) (by norm_num) y
 norm_num at F
 have G:pair 3 3 y=(1+freq y)*(2-freq y)*(pair 2 2 y+pair 1 2 y):=by
  rw [pair_shift22]
  linear_combination (2-freq y)*F.1
 rw [pow_two];nth_rw 2 [G]
 exact cancel_pair_add _ _ _ _ _ _ (plus_ne 1 (by norm_num) y) (minus_ne 2 (by norm_num) y) (by norm_num)

theorem actual_second_singlet_density(y:ℝ):
 base8 y*singlet 8 (line8 y)=core8 y/16+(lowerB8 y+lowerC8 y)/96:=by
 unfold singlet
 rw [mul_add,←mul_div_assoc,mul_add,second_measured_A,second_measured_B,second_measured_C]
 ring

lemma gammaNat(n:ℕ):Real.Gamma ((n+1:ℕ):ℝ)=n.factorial:=gf n

theorem second_values:
 (∫y,core8 y)=8/7 ∧ (∫y,lowerB8 y)=6/7 ∧ (∫y,lowerC8 y)=6/7:=by
 unfold core8 lowerB8 lowerC8
 rw [barnes (by norm_num) (by norm_num) (by norm_num) (by norm_num),
     barnes (by norm_num) (by norm_num) (by norm_num) (by norm_num),
     barnes (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
 unfold four
 have g4:Real.Gamma 4=6:=by simpa [Nat.factorial] using gammaNat 3
 have g5:Real.Gamma 5=24:=by simpa [Nat.factorial] using gammaNat 4
 have g6:Real.Gamma 6=120:=by simpa [Nat.factorial] using gammaNat 5
 have g9:Real.Gamma 9=40320:=by simpa [Nat.factorial] using gammaNat 8
 have g10:Real.Gamma 10=362880:=by simpa [Nat.factorial] using gammaNat 9
 have g3:Real.Gamma 3=2:=by simpa [Nat.factorial] using gammaNat 2
 norm_num [g3,g4,g5,g6,g9,g10]

theorem actual_second_singlet_integral:
 (∫y,base8 y*singlet 8 (line8 y))=5/56:=by
 simp_rw [actual_second_singlet_density]
 have H:Integrable core8:=by
   change Integrable (fun y=>pair 3 3 y*pair 2 2 y)
   simpa [phase] using pair_product_int (a:=3) (b:=3) (c:=2) (d:=2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
 have B:Integrable lowerB8:=by
   change Integrable (fun y=>pair 3 3 y*pair 2 1 y)
   simpa [phase] using pair_product_int (a:=3) (b:=3) (c:=2) (d:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
 have C:Integrable lowerC8:=by
   change Integrable (fun y=>pair 3 3 y*pair 1 2 y)
   simpa [phase] using pair_product_int (a:=3) (b:=3) (c:=1) (d:=2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
 have J:Integrable (fun y=>(lowerB8 y+lowerC8 y)/96):=(B.add C).div_const _
 have K:Integrable (fun y=>core8 y/16):=H.div_const _
 rw [integral_add K J,integral_div,integral_div,
  integral_add B C,second_values.1,second_values.2.1,second_values.2.2]
 norm_num

theorem same_second_double_pole:
 Tendsto (fun w:ℂ=>w^2*Gamma (w-1)^2) (𝓝[≠] 0) (𝓝 1):=by
 have G:=gamma_pole 1
 norm_num [puncturedGamma] at G
 have H:=G.pow 2
 norm_num at H
 apply H.congr'
 filter_upwards with w
 simp [puncturedGamma] <;>ring

theorem measured_second_log(L:ℂ):
 Tendsto (fun w:ℂ=>w^2*Gamma (w-1)^2*logCharacter L w) (𝓝[≠] 0) (𝓝 (-L)):=by
 simpa using same_second_double_pole.mul (actual_character L)

def unitSecond:ℂ:= -18*(∫y,base8 y*singlet 8 (line8 y))
theorem unit_second_raw:unitSecond= -45/28:=by
 rw [unitSecond,actual_second_singlet_integral];norm_num

#print axioms actual_second_singlet_integral
#print axioms measured_second_log
#print axioms unit_second_raw
end AdS5CFT4.Protected.HiddenTen.ThreeRow
