import AdS5CFT4.Localization.GapBorelKernel
/-! # Every finite-rank original Gaussian Matsubara mode equals the
independently constructed Borel density's actual Laplace readout.
No arbitrary exchange of divergent perturbative expansions: only a
finite polynomial expansion, real scaling, and verified measured IBP.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset
open scoped NNReal
namespace AdS5CFT4.Localization.GapBorel
open DGWThreeIBP JointHermite MassKernel MassLaplacianKernel

def f(n j:ℕ)(s z:ℝ):ℝ:=gaussianPDFReal 0 2 z*(term j (s*z)*gapWeight n z)

theorem original_mode(n j:ℕ)(s:ℝ):gapMode n j s=∫z:ℝ,f n j s z:=by
  rw [gapMode,integral_gaussianReal_eq_integral_smul (by norm_num:(2:ℝ≥0)≠0)]
  rfl

theorem term_scaled(j:ℕ)(r:ℝ):
    term j (p j*r)=3/(p j)*(r^2-r^4)/(den r)^4:=by
  have P:=p_pos j
  unfold term den
  rw [show (p j)^2+(p j*r)^2=(p j)^2*(1+r^2) by ring]
  field_simp [P.ne',(by positivity:1+r^2≠0)] <;>ring

theorem scaled_gap(n:ℕ){b Z:ℝ}(B:b^2=4*Z)(r:ℝ):
    gapWeight n (b*r)=∑h∈indices n,c n h*Z^h*r^(2*h):=by
  rw [actual_even]
  unfold indices
  apply sum_congr rfl
  intro h _
  rw [mul_pow,pow_mul b, B,mul_pow]
  unfold c
  ring

theorem delta_formula(Z r:ℝ)(h:ℕ):
    e Z r*r^(2*h)*(r^2-r^4)/(den r)^4=delta Z h r:=by
  unfold delta w
  rw [show 2*(h+1)=2*h+2 by omega,show 2*(h+2)=2*h+4 by omega,pow_add,pow_add]
  ring

theorem mode_scale(n j:ℕ){Y:ℝ}(H:0 < Y)(r:ℝ):
    f n j (1/(2*sqrt Y)) (2*p j*sqrt Y*r)=
      3/(2*p j*sqrt π)*(∑h∈indices n,c n h*((p j)^2*Y)^h*delta ((p j)^2*Y) h r):=by
  let b:=2*p j*sqrt Y
  let Z:=(p j)^2*Y
  have P:=p_pos j
  have S:=sqrt_pos.2 H
  have B:b^2=4*Z:=by unfold b Z;rw [mul_pow,sq_sqrt H.le];ring
  have E:(1/(2*sqrt Y))*(b*r)=p j*r:=by unfold b;field_simp [S.ne']
  have A:sqrt (2*π*2)=2*sqrt π:=by rw [show 2*π*2=4*π by ring,sqrt_mul (by norm_num:0≤(4:ℝ))];norm_num
  change f n j (1/(2*sqrt Y)) (b*r)=3/(2*p j*sqrt π)*(∑h∈indices n,c n h*Z^h*delta Z h r)
  unfold f
  rw [scaled_gap n B r,E,term_scaled,gaussianPDFReal]
  simp only [NNReal.coe_ofNat,sub_zero,A,mul_pow,B]
  rw [show -(4*Z*r^2)/(2*2)= -Z*r^2 by ring]
  change (2*sqrt π)⁻¹*e Z r*(3/(p j)*(r^2-r^4)/(den r)^4*(∑h∈indices n,c n h*Z^h*r^(2*h)))=_
  simp only [mul_sum]
  apply sum_congr rfl
  intro h _
  rw [←delta_formula]
  ring

theorem exact_mode(n j:ℕ){Y:ℝ}(H:0 < Y):
    gapMode n j (1/(2*sqrt Y))=
      2*(sqrt Y/sqrt π)*(∫r:ℝ,e ((p j)^2*Y) r*generatedB n (r^2)):=by
  let b:=2*p j*sqrt Y
  let Z:=(p j)^2*Y
  have P:=p_pos j
  have B:0<b:=by unfold b;positivity
  have U:0<Z:=by unfold Z;positivity
  let g:=f n j (1/(2*sqrt Y))
  have C:=Measure.integral_comp_mul_left g b
  have E(r:ℝ):g (b*r)=3/(2*p j*sqrt π)*(∑h∈indices n,c n h*Z^h*delta Z h r):=mode_scale n j H r
  rw [show (fun r:ℝ↦g (b*r))=(fun r↦3/(2*p j*sqrt π)*(∑h∈indices n,c n h*Z^h*delta Z h r)) from funext E,
    integral_const_mul,abs_of_pos (inv_pos.mpr B),smul_eq_mul] at C
  rw [original_mode]
  change (∫z,g z)=_
  have D:(∫z,g z)=b*(3/(2*p j*sqrt π)*(∫r:ℝ,∑h∈indices n,c n h*Z^h*delta Z h r)):=by
    rw [C];field_simp [B.ne']
  rw [D,integral_finsetSum _ (fun h _↦(delta_int U h).const_mul (c n h*Z^h)),generated_measured U]
  simp_rw [integral_const_mul]
  unfold b
  field_simp [P.ne',(sqrt_pos.2 pi_pos).ne'] <;>ring
#print axioms exact_mode
end AdS5CFT4.Localization.GapBorel
