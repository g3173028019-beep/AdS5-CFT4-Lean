import AdS5CFT4.Localization.GapBorelMode
import AdS5CFT4.Localization.GapBorelL1
import AdS5CFT4.Localization.GapBorelZeroMoment
/-! A single finite-polynomial Borel transform of the actual variance-two
Gaussian Matsubara insertion, applicable to any selected orbital
density. The A-series construction is reused at the universal rational
integration-by-parts step, without carrying over its specific sea.
Both parity-root and axis densities will enter this same transform. -/
noncomputable section
open Real Finset Polynomial MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace AdS5CFT4.Localization.RootBorel
open GapBorel DGWThreeIBP MassKernel MassLaplacianKernel

def coeff(P:ℝ[X])(h:ℕ):ℝ:=P.coeff (2*h)*4^h
def ix(P:ℝ[X]):Finset ℕ:=range (P.natDegree+1)
def B(P:ℝ[X])(t:ℝ):ℝ:=3/2*∑h∈ix P,coeff P h*D h t

lemma actual_even(P:ℝ[X])(H:∀x:ℝ,P.eval (-x)=P.eval x)(z:ℝ):
    P.eval z=∑h∈ix P,P.coeff (2*h)*z^(2*h):=by
  rw [ix,←even_part,H];ring
lemma scaled(P:ℝ[X])(H:∀x:ℝ,P.eval (-x)=P.eval x){b Z:ℝ}(S:b^2=4*Z)(r:ℝ):
    P.eval (b*r)=∑h∈ix P,coeff P h*Z^h*r^(2*h):=by
  rw [actual_even P H]
  apply sum_congr rfl
  intro h _
  rw [mul_pow,pow_mul b,S,mul_pow]
  unfold coeff
  ring
lemma b_int(P:ℝ[X]){Z:ℝ}(H:0<Z):
    Integrable (fun r:ℝ↦e Z r*B P (r^2)):=by
  have I:= (integrable_finsetSum (ix P) (fun h _↦(D_int H h).const_mul (coeff P h))).const_mul (3/2)
  apply I.congr
  filter_upwards with r
  change 3/2*(∑h∈ix P,coeff P h*(e Z r*D h (r^2)))=e Z r*B P (r^2)
  unfold B
  simp only [mul_sum]
  apply sum_congr rfl;intro h _;ring
lemma b_measured(P:ℝ[X]){Z:ℝ}(H:0<Z):
    (∫r:ℝ,e Z r*B P (r^2))=3/2*∑h∈ix P,coeff P h*Z^h*(∫r:ℝ,delta Z h r):=by
  have E:(fun r:ℝ↦e Z r*B P (r^2))=(fun r↦3/2*∑h∈ix P,coeff P h*(e Z r*D h (r^2))):=by
    funext r
    unfold B
    rw [←mul_assoc,mul_comm (e Z r) (3/2),mul_assoc,mul_sum]
    congr 1
    apply sum_congr rfl;intro h _;ring
  rw [E,integral_const_mul,integral_finsetSum _ (fun h _↦(D_int H h).const_mul _)]
  congr 1
  apply sum_congr rfl;intro h _
  rw [integral_const_mul,D_measured H];ring

def mode(P:ℝ[X])(j:ℕ)(s:ℝ):ℝ:=∫z:ℝ,term j (s*z)*P.eval z ∂gaussianReal 0 2
def f(P:ℝ[X])(j:ℕ)(s z:ℝ):ℝ:=gaussianPDFReal 0 2 z*(term j (s*z)*P.eval z)
lemma mode_measure(P:ℝ[X])(j:ℕ)(s:ℝ):mode P j s=∫z:ℝ,f P j s z:=by
  rw [mode,integral_gaussianReal_eq_integral_smul (by norm_num:(2:ℝ≥0)≠0)]
  rfl
lemma mode_scale(P:ℝ[X])(E:∀x:ℝ,P.eval (-x)=P.eval x)(j:ℕ){Y:ℝ}(H:0<Y)(r:ℝ):
    f P j (1/(2*sqrt Y)) (2*p j*sqrt Y*r)=
      3/(2*p j*sqrt π)*∑h∈ix P,coeff P h*((p j)^2*Y)^h*delta ((p j)^2*Y) h r:=by
  let b:=2*p j*sqrt Y
  let Z:=(p j)^2*Y
  have Pj:=p_pos j
  have S:=sqrt_pos.2 H
  have B2:b^2=4*Z:=by unfold b Z;rw [mul_pow,sq_sqrt H.le];ring
  have T:(1/(2*sqrt Y))*(b*r)=p j*r:=by unfold b;field_simp [S.ne']
  have A:sqrt (2*π*2)=2*sqrt π:=by rw [show 2*π*2=4*π by ring,sqrt_mul (by norm_num:0≤(4:ℝ))];norm_num
  change f P j (1/(2*sqrt Y)) (b*r)=3/(2*p j*sqrt π)*(∑h∈ix P,coeff P h*Z^h*delta Z h r)
  unfold f
  rw [scaled P E B2 r,T,term_scaled,gaussianPDFReal]
  simp only [NNReal.coe_ofNat,sub_zero,A,mul_pow,B2]
  rw [show -(4*Z*r^2)/(2*2)= -Z*r^2 by ring]
  change (2*sqrt π)⁻¹*e Z r*(3/(p j)*(r^2-r^4)/(den r)^4*(∑h∈ix P,coeff P h*Z^h*r^(2*h)))=_
  simp only [mul_sum]
  apply sum_congr rfl;intro h _
  rw [←delta_formula]
  ring
theorem mode_exact(P:ℝ[X])(E:∀x:ℝ,P.eval (-x)=P.eval x)(j:ℕ){Y:ℝ}(H:0<Y):
    mode P j (1/(2*sqrt Y))=2*(sqrt Y/sqrt π)*(∫r:ℝ,e ((p j)^2*Y) r*B P (r^2)):=by
  let b:=2*p j*sqrt Y
  let Z:=(p j)^2*Y
  have Pj:=p_pos j
  have Bb:0<b:=by unfold b;positivity
  have U:0<Z:=by unfold Z;positivity
  let g:=f P j (1/(2*sqrt Y))
  have C:=Measure.integral_comp_mul_left g b
  have E1(r:ℝ):g (b*r)=3/(2*p j*sqrt π)*(∑h∈ix P,coeff P h*Z^h*delta Z h r):=mode_scale P E j H r
  rw [show (fun r:ℝ↦g (b*r))=(fun r↦3/(2*p j*sqrt π)*(∑h∈ix P,coeff P h*Z^h*delta Z h r)) from funext E1,
    integral_const_mul,abs_of_pos (inv_pos.mpr Bb),smul_eq_mul] at C
  rw [mode_measure]
  change (∫z,g z)=_
  have T:(∫z,g z)=b*(3/(2*p j*sqrt π)*(∫r:ℝ,∑h∈ix P,coeff P h*Z^h*delta Z h r)):=by
    rw [C];field_simp [Bb.ne']
  rw [T,integral_finsetSum _ (fun h _↦(delta_int U h).const_mul (coeff P h*Z^h)),b_measured P U]
  simp_rw [integral_const_mul]
  unfold b
  field_simp [Pj.ne',(sqrt_pos.2 pi_pos).ne'] <;>ring

#print axioms mode_exact
end AdS5CFT4.Localization.RootBorel
