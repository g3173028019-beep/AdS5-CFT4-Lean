import AdS5CFT4.Gauge.CoulombDiskJostGauss
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Absolute input-free modulus of the actual Gauss connection.
Reflection at the integer and half-integer vertical lines
is applied directly to the Gamma ratio; positive p is the
dimensionless above-gap radial wave number. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskJost
open Complex Real
open scoped ComplexConjugate
theorem gamma_vertical {p:ℝ}(pp:0<p):
    normSq (Complex.Gamma (1-(p:ℂ)*I))=π*p/Real.sinh (π*p):=by
  let z:= -(p:ℂ)*I
  have nz:z≠0:=mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr pp.ne')) I_ne_zero
  have E:conj (1+z)=1-z:=by simp [z]
  have S:Complex.sin (Real.pi*z)= -(Real.sinh (Real.pi*p):ℂ)*I:=by
    rw [show (Real.pi:ℂ)*z= -(((Real.pi*p:ℝ):ℂ)*I) by dsimp [z];push_cast;ring,
      Complex.sin_neg,Complex.sin_mul_I,←ofReal_sinh];ring
  have W:Complex.Gamma (1+z)*Complex.Gamma (1-z)=Real.pi*z/Complex.sin (Real.pi*z):=by
    rw [add_comm (1:ℂ),Complex.Gamma_add_one _ nz, mul_assoc,Complex.Gamma_mul_Gamma_one_sub];ring
  have Q:((normSq (Complex.Gamma (1+z)):ℝ):ℂ)=Real.pi*z/Complex.sin (Real.pi*z):=by
    rw [←mul_conj,←Complex.Gamma_conj,E,W]
  have V:1-(p:ℂ)*I=1+z:=by dsimp [z];ring
  have n:Real.sinh (Real.pi*p)≠0:=(Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos pp)).ne'
  apply ofReal_injective
  rw [V,Q,S]
  unfold z
  push_cast
  field_simp [ofReal_ne_zero.mpr n,I_ne_zero] <;>ring
theorem gamma_half_vertical(p:ℝ):
    normSq (Complex.Gamma (1/2-(p:ℂ)*I))=Real.pi/Real.cosh (Real.pi*p):=by
  let z:ℂ:=1/2-(p:ℂ)*I
  have E:conj z=1-z:=by dsimp [z];simp only [map_sub,map_div₀,map_one,map_ofNat,map_mul,conj_ofReal,conj_I];ring
  have S:Complex.sin (Real.pi*z)=(Real.cosh (Real.pi*p):ℂ):=by
    rw [show (Real.pi:ℂ)*z=((Real.pi/2:ℝ):ℂ)+(-((Real.pi*p:ℝ):ℂ))*I by dsimp [z];push_cast;ring,
      Complex.sin_add_mul_I,Complex.cosh_neg,Complex.sinh_neg,←ofReal_sin,←ofReal_cos,←ofReal_cosh,←ofReal_sinh]
    simp
  have Q:((normSq (Complex.Gamma z):ℝ):ℂ)=Real.pi/Complex.sin (Real.pi*z):=by
    rw [←mul_conj,←Complex.Gamma_conj,E,Complex.Gamma_mul_Gamma_one_sub]
  change normSq (Complex.Gamma z)=_
  apply ofReal_injective
  rw [Q,S,ofReal_div]
theorem gamma_three_halves(p:ℝ):
    normSq (Complex.Gamma (3/2-(p:ℂ)*I))=
      (1/4+p^2)*Real.pi/Real.cosh (Real.pi*p):=by
  let z:ℂ:=1/2-(p:ℂ)*I
  have N:z≠0:=by intro e;have A:=congrArg Complex.re e;simp [z,Complex.mul_re] at A
  have E:3/2-(p:ℂ)*I=z+1:=by unfold z;ring
  have K:normSq z=1/4+p^2:=by unfold z;rw [normSq_apply];simp [Complex.mul_re,Complex.mul_im];ring
  rw [E,Complex.Gamma_add_one _ N,normSq_mul,K]
  change (1/4+p^2)*normSq (Complex.Gamma (1/2-(p:ℂ)*I))=_
  rw [gamma_half_vertical];ring
theorem actual_threehalf_real:normSq (Complex.Gamma (3/2))=Real.pi/4:=by
  have E:Complex.Gamma (3/2)=((Real.Gamma (3/2:ℝ)):ℂ):=by
    rw [←Complex.Gamma_ofReal];norm_num
  have A:Real.Gamma (3/2)=Real.sqrt Real.pi/2:=by
    rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
    ring
  rw [E,normSq_ofReal,A,←pow_two,div_pow,Real.sq_sqrt Real.pi_pos.le]
  norm_num
theorem actual_amp_norm {p:ℝ}(pp:0<p):
    normSq (uvAmp p)=4*p*Real.cosh (Real.pi*p)/(Real.pi*(p^2+1/4)*Real.sinh (Real.pi*p)):=by
  have E:uvAmp p=Complex.Gamma (1-(p:ℂ)*I)/(Complex.Gamma (3/2)*Complex.Gamma (3/2-(p:ℂ)*I)):=by
    unfold uvAmp connection2 aParam bParam
    congr 1 <;>ring_nf
  rw [E,normSq_div,normSq_mul,gamma_vertical pp,actual_threehalf_real,gamma_three_halves]
  have A:=Real.cosh_pos (Real.pi*p)
  have B:=Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos pp)
  field_simp [Real.pi_ne_zero,A.ne',B.ne',show p^2+1/4≠0 by positivity];ring
theorem actual_amp_nonzero {p:ℝ}(pp:0<p):uvAmp p≠0:=by
  have P:0<normSq (uvAmp p):=by
    rw [actual_amp_norm pp]
    have A:=Real.cosh_pos (Real.pi*p)
    have B:=Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos pp)
    positivity
  exact Complex.normSq_pos.mp P
#print axioms actual_amp_norm
#print axioms actual_amp_nonzero
end AdS5CFT4.Gauge.CoulombDiskJost
