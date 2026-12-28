import AdS5CFT4.Protected.ShadowRieszConvolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-! The actual seven-real-dimensional Euclidean vacuum integrals
for the leading uniform UV region of the scalar planar and crossed
double boxes. At this dimension the two inner line powers 3,1 and
2,2 meet the genuine Riesz absolute-convergence conditions.
The UV extraction by deleting external momenta is the standard
physical input; these are not scaleless integrals over both loops. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleBoxUV
open Real MeasureTheory
open AdS5CFT4.Protected.Witten (E)
open AdS5CFT4.Protected.Shadow

abbrev E7 := E 7

def innerEdges(a b:ℕ)(p q:E7):ℝ :=
  ((‖p‖^2)^a)⁻¹*((‖p+q‖^2)^b)⁻¹

theorem actual_pair(a b:ℕ)(p q:E7):
    innerEdges a b p q=pairRiesz (a:ℝ) (b:ℝ) 0 (-q) p:=by
  unfold innerEdges pairRiesz riesz
  rw [dist_zero_right,dist_eq_norm,sub_neg_eq_add,rpow_neg (by positivity),rpow_neg (by positivity),
    rpow_natCast,rpow_natCast]

theorem inner_L1(a b:ℕ)(ha:0<a)(hb:0<b)(hA:(a:ℝ)<7/2)(hB:(b:ℝ)<7/2)
    (hs:(7:ℝ)/2<a+b)(q:E7)(hq:q≠0):
    Integrable (fun p=>innerEdges a b p q):=by
  simp_rw [actual_pair]
  apply pairRiesz_L1 (a:ℝ) (b:ℝ) (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by simpa using hA) (by simpa using hB) (by simpa using hs)
  simpa [eq_comm] using hq

theorem gammaThreeHalf:Gamma (3/2:ℝ)=sqrt π/2:=by
  rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq]
  ring
theorem gammaFiveHalf:Gamma (5/2:ℝ)=3*sqrt π/4:=by
  rw [show (5/2:ℝ)=3/2+1 by norm_num,Gamma_add_one (by norm_num),gammaThreeHalf]
  ring
theorem gammaThree:Gamma (3:ℝ)=2:=by
  rw [show (3:ℝ)=2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_two]
  norm_num

theorem pi_seven_half:π^((7:ℝ)/2)=π^3*sqrt π:=by
  rw [show (7:ℝ)/2=(3:ℕ)+(1/2:ℝ) by norm_num,
    rpow_add pi_pos,rpow_natCast,←sqrt_eq_rpow]

theorem planarCoeff:convCoeff 7 3 1=3*π^5/16:=by
  rw [coeff_gamma (n:=7) 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [excess]
  rw [pi_seven_half,Gamma_one_half_eq,gammaFiveHalf]
  have H:(sqrt π)^2=π:=sq_sqrt pi_nonneg
  linear_combination (3*π^3/16)*((sqrt π)^2+π)*H

theorem crossedCoeff:convCoeff 7 2 2=π^5/8:=by
  rw [coeff_gamma (n:=7) 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [excess]
  rw [pi_seven_half,Gamma_one_half_eq,gammaThreeHalf]
  have H:(sqrt π)^2=π:=sq_sqrt pi_nonneg
  linear_combination π^3*( (sqrt π)^2+π)/8*H

theorem actual_planar_inner(q:E7)(hq:q≠0):
    (∫p:E7,innerEdges 3 1 p q)=3*π^5/(16*‖q‖):=by
  simp_rw [actual_pair]
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  rw [actual_riesz_convolution (n:=7) 3 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0 (-q) (by simpa [eq_comm] using hq),planarCoeff]
  norm_num [excess,dist_zero_left]
  rw [rpow_neg_one]
  ring

theorem actual_crossed_inner(q:E7)(hq:q≠0):
    (∫p:E7,innerEdges 2 2 p q)=π^5/(8*‖q‖):=by
  simp_rw [actual_pair]
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  rw [actual_riesz_convolution (n:=7) 2 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0 (-q) (by simpa [eq_comm] using hq),crossedCoeff]
  norm_num [excess,dist_zero_left]
  rw [rpow_neg_one]
  ring

end AdS5CFT4.Perturbative.DoubleBoxUV
#print axioms AdS5CFT4.Perturbative.DoubleBoxUV.actual_planar_inner
#print axioms AdS5CFT4.Perturbative.DoubleBoxUV.actual_crossed_inner
