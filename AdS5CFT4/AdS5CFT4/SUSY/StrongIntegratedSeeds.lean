import AdS5CFT4.SUSY.StrongMellinTriangle

/-! # Strong-coupling 2222 integrated Mellin seeds
The p=s/2 variables use Re p=Re q=Re r=2/3 and p+q+r=2.
Each old ds/(2πi) gives twice the normalized line measure after s=2p,
so the prefactor in (B.2) becomes −1/2, not −1/8. The supergravity
amplitude is 1/((s−2)(t−2)(u−2)), without the separate 8/c. -/
open MeasureTheory Real
noncomputable section
namespace AdS5CFT4.SUSY.StrongIntegrated
open BetaContour

abbrev p₀:ℝ:=2/3
abbrev b₀:ℝ:=4/3
def P (x:ℝ):ℂ:=(p₀:ℂ)+freq x
def kernel (x y:ℝ):=pair p₀ b₀ x*pair p₀ b₀ y*pair p₀ b₀ (-(x+y))
abbrev Amp:=ℂ→ℂ→ℂ→ℂ
def contour (M:Amp):ℂ:= -(1/2:ℂ)*∫y:ℝ,∫x:ℝ,kernel x y*M (P x) (P y) (P (-(x+y)))
def sg (p q r:ℂ):ℂ:=1/((2*p-2)*(2*q-2)*(2*r-2))
def rise (z:ℂ):ℕ→ℂ | 0=>1 | n+1=>rise z n*(z+n)
def marked (i j k:ℕ):Amp:=fun p q r↦rise p i*rise q j*rise r k
def weight (i j k:ℕ):ℝ:=
  6*((i+1).factorial:ℝ)*((j+1).factorial:ℝ)*((k+1).factorial:ℝ)*((i+j+k+1).factorial:ℝ)/((i+j+k+5).factorial:ℝ)

theorem constraint (x y:ℝ):P x+P y+P (-(x+y))=2:=by
  unfold P freq;push_cast;ring

theorem re_p (x:ℝ):(P x).re=p₀:=by simp [P,freq]
theorem recurrent {z:ℂ}(h:0<z.re)(i:ℕ):Complex.Gamma (z+i)=Complex.Gamma z*rise z i:=by
  induction i with
  | zero=>simp [rise]
  | succ i ih=>
    have n:z+i≠0:=by intro bad;have B:=congrArg Complex.re bad;simp at B;linarith only [B,h,Nat.cast_nonneg (α:=ℝ) i]
    rw [Nat.cast_succ,←add_assoc,Complex.Gamma_add_one _ n,ih,rise];ring

theorem shift_mark (i:ℕ)(x:ℝ):
    pair p₀ b₀ x*rise (P x) i=pair (p₀+i) b₀ x := by
  unfold pair;push_cast only [Complex.ofReal_add,Complex.ofReal_natCast];rw [show (p₀:ℂ)+i+freq x=P x+i by unfold P;ring,recurrent (by rw [re_p];norm_num)];unfold P;ring

theorem measure_mark (i j k:ℕ):contour (marked i j k)=
    -(1/2:ℂ)*six (p₀+i) b₀ (p₀+j) b₀ (p₀+k) b₀ := by
  unfold contour;apply congrArg (fun z:ℂ↦ -(1/2:ℂ)*z)
  unfold six
  apply integral_congr_ae;filter_upwards with y
  rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with x
  unfold kernel marked
  rw [←shift_mark,←shift_mark,←shift_mark];ring

theorem gamma_factor (a b c:ℕ):six (p₀+a) b₀ (p₀+b) b₀ (p₀+c) b₀=(weight a b c:ℂ) := by
  rw [collapse_six (by positivity) (by norm_num) (by positivity) (by norm_num) (by positivity) (by norm_num)]
  congr 1
  have J (i:ℕ):p₀+i+b₀=((i+1:ℕ):ℝ)+1:=by push_cast;ring
  have K:p₀+a+(p₀+b)+(p₀+c)=((a+b+c+1:ℕ):ℝ)+1:=by push_cast;ring
  have H:b₀+b₀+b₀=4:=by norm_num
  rw [J,J,J,K,H,show (4:ℝ)+(((a+b+c+1:ℕ):ℝ)+1)=((a+b+c+5:ℕ):ℝ)+1 by push_cast;ring]
  simp only [Real.Gamma_nat_eq_factorial]
  rw [show (4:ℝ)=((3:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial]
  unfold weight;norm_num;ring

theorem mark_value (i j k:ℕ):contour (marked i j k)= -(1/2:ℂ)*(weight i j k:ℂ):=by
  rw [measure_mark,gamma_factor]

private theorem sg_leg (x:ℝ):pair p₀ b₀ x/(2*P x-2)= -(1/2:ℂ)*pair p₀ (1/3) x := by
  have R:0<((1/3:ℂ)-freq x).re:=by norm_num [freq]
  have n:(1/3:ℂ)-freq x≠0:=fun H↦by rw [H,Complex.zero_re] at R;exact (lt_irrefl 0 R)
  have p:2*P x-2= -2*((1/3:ℂ)-freq x):=by unfold P;push_cast;ring
  unfold pair
  rw [p,show ((b₀:ℝ):ℂ)-freq x=(1/3:ℂ)-freq x+1 by push_cast;ring,Complex.Gamma_add_one _ n]
  push_cast only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat];apply (div_eq_iff (mul_ne_zero (by norm_num) n)).mpr;ring

theorem supergravity : contour sg=(1/32:ℂ) := by
  have T:(∫y:ℝ,∫x:ℝ,kernel x y*sg (P x) (P y) (P (-(x+y))))=
      -(1/8:ℂ)*six p₀ (1/3) p₀ (1/3) p₀ (1/3) := by
    unfold six;rw [←integral_const_mul]
    apply integral_congr_ae;filter_upwards with y
    rw [←mul_assoc,←integral_const_mul]
    apply integral_congr_ae;filter_upwards with x
    unfold kernel sg
    calc _=(pair p₀ b₀ x/(2*P x-2))*(pair p₀ b₀ y/(2*P y-2))*(pair p₀ b₀ (-(x+y))/(2*P (-(x+y))-2)):=by simp only [one_div,div_eq_mul_inv,mul_inv_rev];ring
         _=_:=by simp_rw [sg_leg];ring
  unfold contour;rw [T,collapse_six (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [show Gamma 3=2 by rw [show (3:ℝ)=2+1 by norm_num,Real.Gamma_add_one (by norm_num : (2:ℝ)≠0)];norm_num]

theorem R_four:contour (marked 0 0 0)= -(1/40:ℂ):=by rw [mark_value];norm_num [weight]

#print axioms supergravity
#print axioms R_four
end AdS5CFT4.SUSY.StrongIntegrated
