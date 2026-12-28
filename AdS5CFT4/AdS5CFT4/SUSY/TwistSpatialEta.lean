import AdS5CFT4.SUSY.TwistSpatialKK
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Normed
/-! Actual absolutely convergent exponential eta regulator for the
non-vectorlike KK spectrum n+α. For α=2/3 it has a nonzero limiting
spectral asymmetry, giving level N from the three adjoint towers
in the parity-odd sign convention of arXiv:2405.03739 §2.5.1.
The contribution of one massive 3d adjoint Dirac determinant and
the choice of 4d-compatible regulator/counterterm are explicit
physical input, not a purported derivation of the full quantum path
integral. -/
noncomputable section
open Real Filter Topology BigOperators
namespace AdS5CFT4.SUSY.SpatialTwist
def plusTail(a ε:ℝ)(n:ℕ):ℝ:=Real.exp (-ε*((n:ℝ)+a))
def minusTail(a ε:ℝ)(n:ℕ):ℝ:=Real.exp (-ε*((n:ℝ)+1-a))
def etaReg(a ε:ℝ):ℝ:=∑'n:ℕ,(plusTail a ε n-minusTail a ε n)
lemma geom_exp (ε:ℝ)(h:0<ε):|exp (-ε)|<1:=by
 rw [abs_of_pos (Real.exp_pos _),←Real.exp_zero]
 exact Real.exp_lt_exp.mpr (by linarith)
lemma plus_factor(a ε:ℝ)(n:ℕ):plusTail a ε n=Real.exp (-ε*a)*(Real.exp (-ε))^n:=by
 rw [plusTail,show -ε*((n:ℝ)+a)= -ε*a+(-ε)*(n:ℝ) by ring,Real.exp_add,mul_comm (-ε) (n:ℝ),Real.exp_natCast_mul]
lemma minus_factor(a ε:ℝ)(n:ℕ):minusTail a ε n=Real.exp (-ε*(1-a))*(Real.exp (-ε))^n:=by
 rw [minusTail,show -ε*((n:ℝ)+1-a)= -ε*(1-a)+(-ε)*(n:ℝ) by ring,Real.exp_add,mul_comm (-ε) (n:ℝ),Real.exp_natCast_mul]
theorem summable_diff(a ε:ℝ)(h:0<ε):Summable (fun n=>plusTail a ε n-minusTail a ε n):=by
 simp_rw [plus_factor,minus_factor]
 exact ((summable_geometric_of_abs_lt_one (geom_exp ε h)).mul_left _).sub
       ((summable_geometric_of_abs_lt_one (geom_exp ε h)).mul_left _)
theorem eta_formula(a ε:ℝ)(h:0<ε):
 etaReg a ε=(Real.exp (-ε*a)-Real.exp (-ε*(1-a)))/(1-Real.exp (-ε)):=by
 unfold etaReg
 simp_rw [plus_factor,minus_factor,←sub_mul]
 rw [tsum_mul_left,tsum_geometric_of_abs_lt_one (geom_exp ε h),div_eq_mul_inv]
def num(a ε:ℝ):ℝ:=exp (-ε*a)-exp (-ε*(1-a))
def denom(ε:ℝ):ℝ:=1-exp (-ε)
lemma num_deriv(a:ℝ):HasDerivAt (num a) (1-2*a) 0:=by
 unfold num
 have H:=(((hasDerivAt_id' (0:ℝ)).neg.mul_const a).exp).sub
            (((hasDerivAt_id' (0:ℝ)).neg.mul_const (1-a)).exp)
 convert H using 1 <;>simp <;>ring
lemma denom_deriv:HasDerivAt denom 1 0:=by
 unfold denom
 simpa using ((hasDerivAt_id' (0:ℝ)).neg.exp).const_sub 1
theorem eta_limit(a:ℝ):Tendsto (etaReg a) (𝓝[>]0) (𝓝 (1-2*a)):=by
 have N:= (num_deriv a).tendsto_slope_zero_right
 have D:=denom_deriv.tendsto_slope_zero_right
 simp [num,denom,smul_eq_mul] at N D
 have H:=N.div D one_ne_zero
 simp only [div_one] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with ε h
 have E:0<ε:=h
 rw [eta_formula a ε E]
 have Q:1-exp (-ε)≠0:=sub_ne_zero.mpr (by rw [←exp_zero];exact ne_of_gt (Real.exp_lt_exp.mpr (by linarith)))
 simp only [Pi.div_apply]
 field_simp [E.ne',Q] <;>simp [mul_comm]
theorem physical_eta:Tendsto (etaReg (2/3)) (𝓝[>]0) (𝓝 (-1/3)):=by
 convert eta_limit (2/3) using 1;norm_num
def levelReg(N:ℕ)(ε:ℝ):ℝ:= -3*(N:ℝ)*etaReg (2/3) ε
theorem level_limit(N:ℕ):Tendsto (levelReg N) (𝓝[>]0) (𝓝 (N:ℝ)):=by
 have H:=physical_eta.const_mul (-3*(N:ℝ))
 have E:(-3:ℝ)*(N:ℝ)*(-1/3)=(N:ℝ):=by ring
 rw [E] at H
 exact H
/-- Integer-moded paired massive KK towers have exactly zero eta
after excluding the true zero mode. -/
theorem paired_exact(ε:ℝ):∑'n:ℕ,(exp (-ε*((n:ℝ)+1))-exp (-ε*((n:ℝ)+1)))=0:=by simp
#print axioms eta_formula
#print axioms eta_limit
#print axioms physical_eta
#print axioms level_limit
end AdS5CFT4.SUSY.SpatialTwist
