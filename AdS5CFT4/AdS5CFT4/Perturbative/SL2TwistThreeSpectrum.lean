import AdS5CFT4.Perturbative.SL2TwistThreeSpinSix
/-! # Actual eigenstates and parity doublet of the twist-three spin-six kernel.
Derive linearity on the genuine removable light-ray integrands, then
diagonalize the already measured full 3×3 selected primary mixing.
The two parity-opposite excited levels really share the same
one-loop eigenvalue. The lower state agrees with the expected
twist-three harmonic number at spin six independently of any Baxter
polynomial assumption. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.TwistThree
open Real Set Finset MeasureTheory
open scoped Interval
def integrand3 (f:Shape) (a b t:ℝ):ℝ:=
  (2*f a b-f ((1-t)*a) b-f ((1-t)*a) (b+t*a))/t
def combo (u v w:ℝ):Shape:=fun a b=>u*P a b+v*Q a b+w*T a b
theorem actual_integrand_combo (u v w a b t:ℝ):
    integrand3 (combo u v w) a b t=
      u*integrand3 P a b t+v*integrand3 Q a b t+w*integrand3 T a b t:=by
  unfold integrand3 combo
  ring
theorem P_int (a b:ℝ):IntervalIntegrable (integrand3 P a b) volume 0 1:=by
  apply (mode_int (cP a b)).congr_uIoo
  intro t H
  rw [uIoo_of_le zero_le_one] at H
  exact (P_removes a b H.1.ne').symm
theorem Q_int (a b:ℝ):IntervalIntegrable (integrand3 Q a b) volume 0 1:=by
  apply (mode_int (cQ a b)).congr_uIoo
  intro t H
  rw [uIoo_of_le zero_le_one] at H
  exact (Q_removes a b H.1.ne').symm
theorem T_int (a b:ℝ):IntervalIntegrable (integrand3 T a b) volume 0 1:=by
  apply (mode_int (cT a b)).congr_uIoo
  intro t H
  rw [uIoo_of_le zero_le_one] at H
  exact (T_removes a b H.1.ne').symm
theorem actual_line_combo (u v w a b:ℝ):
    line3 (combo u v w) a b=u*line3 P a b+v*line3 Q a b+w*line3 T a b:=by
  change (∫t in 0..1,integrand3 (combo u v w) a b t)=
    u*(∫t in 0..1,integrand3 P a b t)+v*(∫t in 0..1,integrand3 Q a b t)+
     w*(∫t in 0..1,integrand3 T a b t)
  simp only [actual_integrand_combo]
  rw [intervalIntegral.integral_add ((P_int a b).const_mul u |>.add ((Q_int a b).const_mul v))
      ((T_int a b).const_mul w),intervalIntegral.integral_add ((P_int a b).const_mul u)
      ((Q_int a b).const_mul v),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
theorem actual_H_combo (u v w a b:ℝ):
    cyclicH (combo u v w) a b=u*cyclicH P a b+v*cyclicH Q a b+w*cyclicH T a b:=by
  unfold cyclicH
  rw [actual_line_combo,actual_line_combo,actual_line_combo]
  ring
theorem actual_mixing_matrix (u v w a b:ℝ):
    cyclicH (combo u v w) a b=
      combo ((1913/270)*u-(3283/2160)*v) ((94/135)*u+(6263/540)*v) ((227/20)*w) a b:=by
  rw [actual_H_combo,actual_mix_P,actual_mix_Q,actual_mix_T]
  unfold combo
  ring
def low:Shape:=combo (-49) 8 0
def excitedEven:Shape:=combo (-67) 188 0
def excitedOdd:Shape:=T
theorem actual_low (a b:ℝ):cyclicH low a b=(22/3)*low a b:=by
  unfold low
  rw [actual_mixing_matrix]
  unfold combo
  ring
theorem actual_excitedEven (a b:ℝ):cyclicH excitedEven a b=(227/20)*excitedEven a b:=by
  unfold excitedEven
  rw [actual_mixing_matrix]
  unfold combo
  ring
theorem actual_excitedOdd (a b:ℝ):cyclicH excitedOdd a b=(227/20)*excitedOdd a b:=actual_mix_T a b
theorem actual_even_parity (a b:ℝ):excitedEven (-b) (-a)=excitedEven a b:=by
  unfold excitedEven combo
  rw [P_even,Q_even,T_odd]
  ring
theorem actual_odd_parity (a b:ℝ):excitedOdd (-b) (-a)= -excitedOdd a b:=T_odd a b
theorem actual_low_nonzero:low 1 0≠0:=by norm_num [low,combo,P,Q,T]
theorem actual_even_nonzero:excitedEven 1 0≠0:=by norm_num [excitedEven,combo,P,Q,T]
theorem actual_odd_nonzero:excitedOdd 1 2≠0:=by norm_num [excitedOdd,T]
def physicalH (coupling:ℝ) (f:Shape) (x y z:ℝ):ℝ:=coupling/(8*π^2)*colorH f x y z
theorem actual_gamma_low (coupling x y z:ℝ):physicalH coupling low x y z=
    11*coupling/(12*π^2)*lift low x y z:=by
  unfold physicalH lift
  rw [actual_colorH,actual_low]
  ring
theorem actual_gamma_even (coupling x y z:ℝ):physicalH coupling excitedEven x y z=
    227*coupling/(160*π^2)*lift excitedEven x y z:=by
  unfold physicalH lift
  rw [actual_colorH,actual_excitedEven]
  ring
theorem actual_gamma_odd (coupling x y z:ℝ):physicalH coupling excitedOdd x y z=
    227*coupling/(160*π^2)*lift excitedOdd x y z:=by
  unfold physicalH lift
  rw [actual_colorH,actual_excitedOdd]
  ring
end AdS5CFT4.Perturbative.SL2.TwistThree
#print axioms AdS5CFT4.Perturbative.SL2.TwistThree.actual_mixing_matrix
#print axioms AdS5CFT4.Perturbative.SL2.TwistThree.actual_gamma_low
#print axioms AdS5CFT4.Perturbative.SL2.TwistThree.actual_gamma_even
#print axioms AdS5CFT4.Perturbative.SL2.TwistThree.actual_gamma_odd
