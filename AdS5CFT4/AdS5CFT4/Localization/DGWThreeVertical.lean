import AdS5CFT4.Localization.DGWThreeMassModes
import AdS5CFT4.Localization.DGWThreeBorelKernel
/-! # Exact finite-rank SU(3) measured response = proposed vertical Borel series
The gap density from the actual third colour gives a polynomial
factor under the literal rescaled Matsubara Gaussian integral.
Repeated justified IBP has already identified that independent
radial moment combination with the exact rank-three Jacobi B₃
kernel. Every positive-coupling mode and the absolute measured
summation are now compared, not just the first perturbative terms.
The horizontal/full-period orbit reconstruction is a distinct step.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped NNReal
namespace AdS5CFT4.Localization.DGWThreeGap
open MassKernel MassLaplacianKernel
open DGWThreeIBP
def modeDensity(j:ℕ)(s z:ℝ):ℝ:=
  gaussianPDFReal 0 2 z*((z^6-12*z^4+108*z^2)*term j (s*z)/32)
theorem original_mode(j:ℕ)(s:ℝ):pairMode j s=∫z:ℝ,modeDensity j s z:=by
  rw [mode_radial,←integral_div,integral_gaussianReal_eq_integral_smul (by norm_num:(2:ℝ≥0)≠0)]
  simp only [modeDensity,smul_eq_mul]

def combination(Z r:ℝ):ℝ:=
  Z^2/2*(w Z 8 4 r-w Z 10 4 r)-(3*Z/2)*(w Z 6 4 r-w Z 8 4 r)+(27/8)*(w Z 4 4 r-w Z 6 4 r)
theorem actual_rescaling(j:ℕ){Y:ℝ}(H:0<Y)(r:ℝ):
    modeDensity j (1/(2*sqrt Y)) (2*p j*sqrt Y*r)=
      (6*p j*Y/sqrt π)*combination ((p j)^2*Y) r:=by
  let n:=p j
  let b:=2*n*sqrt Y
  let Z:=n^2*Y
  have P:0<n:=p_pos j
  have S:=sqrt_pos.mpr H
  have bp2:b^2=4*Z:=by unfold b Z;rw [mul_pow,sq_sqrt H.le];ring
  have bp4:b^4=(4*Z)^2:=by rw [show b^4=(b^2)^2 by ring,bp2]
  have bp6:b^6=(4*Z)^3:=by rw [show b^6=(b^2)^3 by ring,bp2]
  have Q:(1/(2*sqrt Y))*(b*r)=n*r:=by unfold b;field_simp [S.ne']
  have A:sqrt (2*π*2)=2*sqrt π:=by rw [show 2*π*2=4*π by ring,sqrt_mul (by norm_num:0≤(4:ℝ))];norm_num
  change modeDensity j (1/(2*sqrt Y)) (b*r)=(6*n*Y/sqrt π)*combination Z r
  unfold modeDensity
  rw [Q,gaussianPDFReal]
  simp only [NNReal.coe_ofNat,sub_zero,A,mul_pow,bp2,bp4,bp6]
  rw [show -(4*Z*r^2)/(2*2)= -Z*r^2 by ring]
  unfold term
  unfold combination w e den
  change _ = _
  rw [show p j=n by rfl]
  rw [show n^2+(n*r)^2=n^2*(1+r^2) by ring]
  field_simp [P.ne', (sqrt_pos.2 pi_pos).ne', (by positivity: 1+r^2≠0)]
  unfold Z
  ring

def shapeN(Z:ℝ)(n:ℕ)(r:ℝ):ℝ:=w Z n 4 r-w Z (n+2) 4 r
theorem shapeN_int{Z:ℝ}(H:0<Z)(n:ℕ):Integrable (shapeN Z n):=
  (integrable_w H n 4).sub (integrable_w H (n+2) 4)
theorem shapeN_measured{Z:ℝ}(H:0<Z)(n:ℕ):
    (∫r:ℝ,shapeN Z n r)=I Z n 4-I Z (n+2) 4:=by
  unfold shapeN I
  exact integral_sub (integrable_w H n 4) (integrable_w H (n+2) 4)
theorem weighted_shapes{Z:ℝ}(H:0<Z)(a b c:ℝ):
    (∫r:ℝ,a*shapeN Z 8 r-b*shapeN Z 6 r+c*shapeN Z 4 r)=
      a*(I Z 8 4-I Z 10 4)-b*(I Z 6 4-I Z 8 4)+c*(I Z 4 4-I Z 6 4):=by
  let f:=fun r:ℝ↦a*shapeN Z 8 r
  let g:=fun r:ℝ↦b*shapeN Z 6 r
  let h:=fun r:ℝ↦c*shapeN Z 4 r
  have F:Integrable f:=(shapeN_int H 8).const_mul a
  have G:Integrable g:=(shapeN_int H 6).const_mul b
  have K:Integrable h:=(shapeN_int H 4).const_mul c
  change (∫r,(f-g+h) r)=_
  rw [integral_add' (F.sub G) K,integral_sub' F G]
  unfold f g h
  rw [integral_const_mul,integral_const_mul,integral_const_mul,
    shapeN_measured H 8,shapeN_measured H 6,shapeN_measured H 4]
theorem combination_integral {Z:ℝ}(H:0<Z):
    (∫r:ℝ,combination Z r)= Z^2/2*(I Z 8 4-I Z 10 4)-
      (3*Z/2)*(I Z 6 4-I Z 8 4)+(27/8)*(I Z 4 4-I Z 6 4):=
  weighted_shapes H _ _ _

theorem exact_mode(j:ℕ){Y:ℝ}(H:0<Y):
    pairMode j (1/(2*sqrt Y))=2*(sqrt Y/sqrt π)*V3 ((p j)^2*Y):=by
  let b:=2*p j*sqrt Y
  let Z:=(p j)^2*Y
  have P:=p_pos j
  have B:0<b:=by unfold b;positivity
  have U:0<Z:=by unfold Z;positivity
  let g:=modeDensity j (1/(2*sqrt Y))
  have C:=Measure.integral_comp_mul_left g b
  have E(r:ℝ):g (b*r)=(6*p j*Y/sqrt π)*combination Z r:=actual_rescaling j H r
  rw [show (fun r:ℝ↦g (b*r))=(fun r↦(6*p j*Y/sqrt π)*combination Z r) from funext E,
    integral_const_mul,abs_of_pos (inv_pos.mpr B),smul_eq_mul] at C
  rw [original_mode]
  change (∫z,g z)=_
  have D:(∫z,g z)=b*((6*p j*Y/sqrt π)*(∫r,combination Z r)):=by rw [C];field_simp [B.ne']
  rw [D,combination_integral U]
  have K:=weighted_identity U
  unfold Z b at *
  linear_combination (sqrt Y/sqrt π)*K

theorem measured_vertical{y:ℝ}(Y:0<y):
    measured (1/(2*sqrt (π*y)))=DGWRankBorelDictionary.vertical 3 y:=by
  have P:0<π*y:=mul_pos pi_pos Y
  rw [←(summation _).tsum_eq]
  simp_rw [exact_mode _ P,tsum_mul_left]
  unfold V3 DGWRankBorelDictionary.vertical
  rw [sqrt_mul pi_pos.le]
  have S:(fun j:ℕ↦DGWRankBorelDictionary.V 3 (p j^2*(π*y)))=
    (fun j↦DGWRankBorelDictionary.V 3 (π*y*p j^2)):=by funext j;congr 1;ring
  rw [S]
  field_simp [(sqrt_pos.2 pi_pos).ne']
#print axioms original_mode
#print axioms exact_mode
#print axioms measured_vertical
end AdS5CFT4.Localization.DGWThreeGap
