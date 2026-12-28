import AdS5CFT4.SUSY.RadialConformalLower

/-! Independent Hilbert-norm calculation of the conformal
lower-spin descendants from the genuine compact P,K algebra.
The Weyl and mixed-spin gaps follow from the positive inner
product. This is not a differentiated position-space two point
function and does not assume a conformal unitarity bound. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialConformal
open scoped InnerProductSpace
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {R:Rep V}{v:V}{d e f:ℝ}(p:Primary R v d e f)
include p

lemma east_L_norm:‖L R false v‖^2=2*e*‖v‖^2:=by
 have H:=R.adjL false v (L R false v)
 change inner ℂ (L R false v) (L R false v)=inner ℂ v (J R false (L R false v)) at H
 rw [J_east_L p,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at H
 have E:=congrArg Complex.re H
 simpa [Complex.mul_re,pow_two] using E
lemma west_L_norm:‖L R true v‖^2=2*f*‖v‖^2:=by
 have H:=R.adjL true v (L R true v)
 change inner ℂ (L R true v) (L R true v)=inner ℂ v (J R true (L R true v)) at H
 rw [J_west_L p,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at H
 have E:=congrArg Complex.re H
 simpa [Complex.mul_re,pow_two] using E
lemma both_L_norm:‖L R false (L R true v)‖^2=(2*e)*(2*f)*‖v‖^2:=by
 have H:=R.adjL false (L R true v) (L R false (L R true v))
 change inner ℂ (L R false (L R true v)) (L R false (L R true v))=
  inner ℂ (L R true v) (J R false (L R false (L R true v))) at H
 rw [J_east_bothL p,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at H
 have E:=congrArg Complex.re H
 have E2:‖L R false (L R true v)‖^2=2*e*‖L R true v‖^2:=by
  simpa [Complex.mul_re,pow_two] using E
 rw [E2,west_L_norm p];ring

omit p
lemma adjP_actual(i j:Fin 2)(u w:V):
 inner ℂ (P R i j u) w=inner ℂ u (K R i j w):=R.adjP i j u w

include p
/-- The actual Gram of the (j_e−1/2,j_w+1/2) component. -/
theorem one_low_norm:
 ‖oneLow R v e‖^2=(2*e)*(2*e+1)*oneGap d e f*‖v‖^2:=by
 let w:=oneLow R v e
 have E:inner ℂ w w=
  inner ℂ (((2*e:ℝ):ℂ) • P R 1 0 v-P R 0 0 (L R false v)) w:=rfl
 rw [inner_sub_left,inner_smul_left,adjP_actual,adjP_actual] at E
 change inner ℂ (oneLow R v e) (oneLow R v e)=
  (starRingEnd ℂ) ((2*e:ℝ):ℂ)*inner ℂ v (K R 1 0 (oneLow R v e))-
  inner ℂ (L R false v) (K R 0 0 (oneLow R v e)) at E
 rw [K_one10 p,K_one00 p,inner_smul_right,inner_smul_right] at E
 simp only [inner_self_eq_norm_sq_to_K] at E
 have F:=congrArg Complex.re E
 simp [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im] at F
 simp only [←Complex.ofReal_pow,Complex.ofReal_re] at F
 rw [east_L_norm p] at F
 rw [F];ring

/-- The actual simultaneous lower-spin component has one
factor of the physical mixed-spin gap, not a square. -/
theorem both_low_norm:
 ‖bothLow R v e f‖^2=(2*e)*(2*e+1)*(2*f)*(2*f+1)*bothGap d e f*‖v‖^2:=by
 let w:=bothLow R v e f
 have E:inner ℂ w w=inner ℂ
  (((2*e*(2*f):ℝ):ℂ) • P R 1 1 v-
    ((2*f:ℝ):ℂ) • P R 0 1 (L R false v)-
    ((2*e:ℝ):ℂ) • P R 1 0 (L R true v)+P R 0 0 (L R false (L R true v))) w:=rfl
 rw [inner_add_left,inner_sub_left,inner_sub_left,inner_smul_left,inner_smul_left,inner_smul_left,
  adjP_actual,adjP_actual,adjP_actual,adjP_actual] at E
 change inner ℂ (bothLow R v e f) (bothLow R v e f)=
  (starRingEnd ℂ) ((2*e*(2*f):ℝ):ℂ)*inner ℂ v (K R 1 1 (bothLow R v e f))-
  (starRingEnd ℂ) ((2*f:ℝ):ℂ)*inner ℂ (L R false v) (K R 0 1 (bothLow R v e f))-
  (starRingEnd ℂ) ((2*e:ℝ):ℂ)*inner ℂ (L R true v) (K R 1 0 (bothLow R v e f))+
  inner ℂ (L R false (L R true v)) (K R 0 0 (bothLow R v e f)) at E
 rw [K_both11 p,K_both01 p,K_both10 p,K_both00 p,
  inner_smul_right,inner_smul_right,inner_smul_right,inner_smul_right] at E
 simp only [inner_self_eq_norm_sq_to_K] at E
 have F:=congrArg Complex.re E
 simp [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im] at F
 simp only [←Complex.ofReal_pow,Complex.ofReal_re] at F
 rw [east_L_norm p,west_L_norm p,both_L_norm p] at F
 rw [F];ring

theorem weyl_gap(hv:v≠0)(he:0<e)(hf:f=0):e+1≤d:=by
 have E:=one_low_norm p
 have hV:0<‖v‖:=norm_pos_iff.mpr hv
 have H:0<(2*e)*(2*e+1)*‖v‖^2:=by positivity
 have N:0≤((2*e)*(2*e+1)*‖v‖^2)*oneGap d e f:=by
  nlinarith only [E,sq_nonneg ‖oneLow R v e‖]
 have G:=nonneg_of_mul_nonneg_right N H
 unfold oneGap at G
 linarith

theorem mixed_gap(hv:v≠0)(he:0<e)(hf:0<f):e+f+2≤d:=by
 have E:=both_low_norm p
 have hV:0<‖v‖:=norm_pos_iff.mpr hv
 have H:0<(2*e)*(2*e+1)*(2*f)*(2*f+1)*‖v‖^2:=by positivity
 have N:0≤((2*e)*(2*e+1)*(2*f)*(2*f+1)*‖v‖^2)*bothGap d e f:=by
  nlinarith only [E,sq_nonneg ‖bothLow R v e f‖]
 have G:=nonneg_of_mul_nonneg_right N H
 unfold bothGap at G
 linarith

theorem mixed_null_at_wall(h:d=e+f+2):bothLow R v e f=0:=by
 have E:=both_low_norm p
 rw [h,bothGap] at E
 have T:‖bothLow R v e f‖^2=0:=by rw [E];ring
 exact norm_eq_zero.mp (by nlinarith [norm_nonneg (bothLow R v e f)])
theorem weyl_null_at_wall(hf:f=0)(h:d=e+1):oneLow R v e=0:=by
 have E:=one_low_norm p
 rw [h,hf,oneGap] at E
 have T:‖oneLow R v e‖^2=0:=by rw [E];ring
 exact norm_eq_zero.mp (by nlinarith [norm_nonneg (oneLow R v e)])

#print axioms one_low_norm
#print axioms both_low_norm
#print axioms weyl_gap
#print axioms mixed_gap
#print axioms mixed_null_at_wall
#print axioms weyl_null_at_wall
end AdS5CFT4.SUSY.RadialConformal
