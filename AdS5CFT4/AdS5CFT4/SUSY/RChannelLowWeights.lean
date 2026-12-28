import AdS5CFT4.SUSY.RChannelProjectionRead

/-! The six genuine R-channel harmonics for external charge
two. Evaluate the actual determinant polynomials using
their original terminating recurrence, including coincident
polarization roots. -/
noncomputable section
open Polynomial
open scoped Polynomial.Bivariate
namespace AdS5CFT4.SUSY.RChannel

lemma leg_zero_poly:leg 0=1:=by norm_num [leg,coeff,←C_mul_X_pow_eq_monomial,C_ofNat]
lemma leg_one_poly:leg 1=1-2*X:=by
 norm_num [leg,coeff,Finset.sum_range_succ,←C_mul_X_pow_eq_monomial,C_ofNat] <;> ring
lemma leg_two_poly:leg 2=1-6*X+6*X^2:=by
 norm_num [leg,coeff,Finset.sum_range_succ,←C_mul_X_pow_eq_monomial,C_ofNat] <;> ring
lemma leg_three_poly:leg 3=1-12*X+30*X^2-20*X^3:=by
 norm_num [leg,coeff,Finset.sum_range_succ,←C_mul_X_pow_eq_monomial,C_ofNat] <;> ring

def sigmaP:P:=ax*bx
def tauP:P:=(1-ax)*(1-bx)
lemma poly_read(n m:ℕ)(f:P)(h:det n m=diff*f):harmonic n m=f:=
 mul_left_cancel₀ diff_ne ((fact n m).symm.trans h)

theorem H00: harmonic 0 0= -2:=by
 apply poly_read;unfold det diff
 norm_num [leg_zero_poly,leg_one_poly,ax,bx,C_ofNat] <;> ring
theorem H10: harmonic 1 0=6*sigmaP-6*tauP:=by
 apply poly_read;unfold det diff sigmaP tauP
 norm_num [leg_zero_poly,leg_two_poly,ax,bx,C_ofNat] <;> ring
theorem H11: harmonic 1 1= -6*sigmaP-6*tauP+2:=by
 apply poly_read;unfold det diff sigmaP tauP
 norm_num [leg_one_poly,leg_two_poly,ax,bx,C_ofNat] <;> ring
theorem H20: harmonic 2 0=
 -20*sigmaP^2+40*sigmaP*tauP+10*sigmaP-20*tauP^2+10*tauP-2:=by
 apply poly_read;unfold det diff sigmaP tauP
 norm_num [leg_zero_poly,leg_three_poly,ax,bx,C_ofNat] <;> ring
theorem H21: harmonic 2 1=20*sigmaP^2-10*sigmaP-20*tauP^2+10*tauP:=by
 apply poly_read;unfold det diff sigmaP tauP
 norm_num [leg_one_poly,leg_three_poly,ax,bx,C_ofNat] <;> ring
theorem H22: harmonic 2 2=
 -20*sigmaP^2-80*sigmaP*tauP+16*sigmaP-20*tauP^2+16*tauP-2:=by
 apply poly_read;unfold det diff sigmaP tauP
 norm_num [leg_two_poly,leg_three_poly,ax,bx,C_ofNat] <;> ring

lemma eval_sigmaP(a b:ℂ):sigmaP.evalEval a b=a*b:=by simp [sigmaP,ax,bx,evalEval];ring
lemma eval_tauP(a b:ℂ):tauP.evalEval a b=(1-a)*(1-b):=by simp [tauP,ax,bx,evalEval]

def rs(a b:ℝ):ℝ:=a*b
def rt(a b:ℝ):ℝ:=(1-a)*(1-b)
theorem realHarm00(a b:ℝ):realHarm 0 0 a b= -2:=by
 unfold realHarm;rw [H00];norm_num [evalEval]
theorem realHarm10(a b:ℝ):realHarm 1 0 a b=6*rs a b-6*rt a b:=by
 unfold realHarm;rw [H10];norm_num [evalEval,sigmaP,tauP,ax,bx,rs,rt,Complex.mul_re,Complex.sub_re] <;> ring
theorem realHarm11(a b:ℝ):realHarm 1 1 a b= -6*rs a b-6*rt a b+2:=by
 unfold realHarm;rw [H11];norm_num [evalEval,sigmaP,tauP,ax,bx,rs,rt,Complex.mul_re,Complex.sub_re,Complex.add_re] <;> ring
theorem realHarm20(a b:ℝ):realHarm 2 0 a b=
 -20*rs a b^2+40*rs a b*rt a b+10*rs a b-20*rt a b^2+10*rt a b-2:=by
 unfold realHarm;rw [H20]
 norm_num [evalEval,sigmaP,tauP,ax,bx,rs,rt,Complex.mul_re,Complex.sub_re,Complex.add_re,pow_two] <;> ring
theorem realHarm21(a b:ℝ):realHarm 2 1 a b=20*rs a b^2-10*rs a b-20*rt a b^2+10*rt a b:=by
 unfold realHarm;rw [H21];norm_num [evalEval,sigmaP,tauP,ax,bx,rs,rt,Complex.mul_re,Complex.sub_re,Complex.add_re,pow_two] <;> ring
theorem realHarm22(a b:ℝ):realHarm 2 2 a b=
 -20*rs a b^2-80*rs a b*rt a b+16*rs a b-20*rt a b^2+16*rt a b-2:=by
 unfold realHarm;rw [H22];norm_num [evalEval,sigmaP,tauP,ax,bx,rs,rt,Complex.mul_re,Complex.sub_re,Complex.add_re,pow_two] <;> ring
#print axioms realHarm00
#print axioms realHarm22
end AdS5CFT4.SUSY.RChannel
