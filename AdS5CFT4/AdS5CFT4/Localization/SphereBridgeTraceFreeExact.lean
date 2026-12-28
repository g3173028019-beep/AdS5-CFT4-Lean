import AdS5CFT4.Localization.SphereBridgeTracelessMatrix
import AdS5CFT4.Localization.SphereBridgeCameronMartin
/-! # Exact two-source U(N)/SU(N) centre relation
Complete the square in the original independent Gaussian increments
along the *actual* two-cut centre dual vector. Its matrix shift is
a scalar identity at both cuts. This yields the exact finite-rank
centre-removal factor for the entire Wilson-pair integral, not
only its moments or asymptotic coefficient.
-/
noncomputable section
open MeasureTheory Finset Filter Real
open scoped Topology Matrix.Norms.Operator
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected.WickReal.Herm
def freePairReal{N m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ)(z:ColourState N m):ℝ:=
    (matrixWilson (tracelessMatrix (sourceMatrix g t d i z))).re*
      (matrixWilson (tracelessMatrix (sourceMatrix g s d k z))).re
def freeJointWilson{N m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ):ℝ:=
    ∫z:ColourState N m,freePairReal g t s d i k z ∂colourMeasure N m
theorem free_pair_factor{N m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ)(z:ColourState N m):
    freePairReal g t s d i k z=Real.exp (-colourDot (centreDual (actualCoeff g t d i) (actualCoeff g s d k)) z)*
      wilsonPairReal g t s d i k z:=by
  unfold freePairReal wilsonPairReal
  rw [free_wilson_factor,free_wilson_factor,←centre_dual_mean,neg_add_rev,Real.exp_add]
  ring
theorem center_shift_pair{N m:ℕ}[NeZero N](g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ)(z:ColourState N m):
    wilsonPairReal g t s d i k (z-centreDual (actualCoeff g t d i) (actualCoeff g s d k))=
      Real.exp (-colourSq (centreDual (N:=N) (actualCoeff g t d i) (actualCoeff g s d k)))*
        wilsonPairReal g t s d i k z:=by
  unfold wilsonPairReal
  rw [source_shift_left,source_shift_right,scalar_shift_wilson,scalar_shift_wilson,
    Complex.mul_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [centre_dual_norm]
  have H:-(coefSq (actualCoeff g t d i)+coefSq (actualCoeff g s d k)+
      2*coefCross (actualCoeff g t d i) (actualCoeff g s d k))/(N:ℝ)=
      -shiftLeft (actualCoeff g t d i) (actualCoeff g s d k) N-
      shiftLeft (actualCoeff g s d k) (actualCoeff g t d i) N:=by
    unfold shiftLeft;rw [coef_cross_comm (actualCoeff g s d k) (actualCoeff g t d i)];ring
  rw [←neg_div,H,sub_eq_add_neg,Real.exp_add]
  ring
theorem centre_dot_neg{N m:ℕ}(h z:ColourState N m):colourDot (-h) z= -colourDot h z:=by
  unfold colourDot;simp [Pi.neg_apply,neg_mul,sum_neg_distrib]
theorem centre_sq_neg{N m:ℕ}(h:ColourState N m):colourSq (-h)=colourSq h:=by
  unfold colourSq;simp [Pi.neg_apply,neg_sq]
theorem exact_free_pair{N m:ℕ}[NeZero N](g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ):
    freeJointWilson (N:=N) g t s d i k=
      Real.exp (-colourSq (centreDual (N:=N) (actualCoeff g t d i) (actualCoeff g s d k))/2)*
        jointWilson (N:=N) g t s d i k:=by
  let h:ColourState N m:=centreDual (actualCoeff g t d i) (actualCoeff g s d k)
  have H:=colour_translate (-h) (wilsonPairReal g t s d i k)
  rw [centre_sq_neg] at H
  simp_rw [centre_dot_neg,←sub_eq_add_neg] at H
  have E(z:ColourState N m):wilsonPairReal g t s d i k (z-h)=Real.exp (-colourSq h)*wilsonPairReal g t s d i k z:=
    center_shift_pair g t s d i k z
  simp_rw [E,integral_const_mul,←mul_assoc,←Real.exp_add] at H
  change freeJointWilson (N:=N) g t s d i k=_
  unfold freeJointWilson
  simp_rw [free_pair_factor]
  change (∫z,Real.exp (-colourDot h z)*wilsonPairReal g t s d i k z ∂colourMeasure N m)=_
  rw [H,show colourSq h/2+-colourSq h= -colourSq h/2 by ring]
  rfl
theorem free_joint_positive{N m:ℕ}[NeZero N](N2:2≤N)(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ):
    0<freeJointWilson (N:=N) g t s d i k:=by
  rw [exact_free_pair]
  have H:=joint_lower (N:=N) N2 g t s 1 d i k
  simp only [one_mul] at H
  exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_le H)
theorem actual_free_pair_i{N m:ℕ}[NeZero N](N2:2≤N)(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ):
    Integrable (freePairReal (N:=N) g t s d i k) (colourMeasure N m):=by
  by_contra H
  have J:=free_joint_positive (N:=N) N2 g t s d i k
  unfold freeJointWilson at J
  rw [integral_undef H] at J
  linarith
theorem centre_sq_scale{N m:ℕ}(h:ColourState N m)(T:ℝ):colourSq (T•h)=T^2*colourSq h:=by
  unfold colourSq
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum]
theorem centre_dual_scale{N m:ℕ}(a b:Fin m→ℝ)(T:ℝ):
    centreDual (N:=N) (T•a) (T•b)=T•centreDual a b:=by unfold centreDual;exact dual_colour_scale ..
theorem exact_scaled_free_pair{N m:ℕ}[NeZero N](g t s T:ℝ)(d:Fin m→ℝ)(i k:ℕ):
    freeJointWilson (N:=N) g (T*t) (T*s) d i k=
      Real.exp (-(T^2*colourSq (centreDual (N:=N) (actualCoeff g t d i) (actualCoeff g s d k)))/2)*
        jointWilson (N:=N) g (T*t) (T*s) d i k:=by
  rw [exact_free_pair,actual_coef_scale,actual_coef_scale,centre_dual_scale,centre_sq_scale]
theorem scaled_free_log_slope{N m:ℕ}[NeZero N](N2:2≤N)(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ):
    Tendsto (fun T:ℝ↦Real.log (freeJointWilson (N:=N) g (T*t) (T*s) d i k)/T^2)
      atTop (𝓝 (optVFree N (actualCoeff g t d i) (actualCoeff g s d k)/2)):=by
  let C:=colourSq (centreDual (N:=N) (actualCoeff g t d i) (actualCoeff g s d k))
  have E:(optSource g t s d i k/2)-C/2=optVFree N (actualCoeff g t d i) (actualCoeff g s d k)/2:=by
    unfold optSource optVFree C
    rw [centre_dual_norm];ring
  have H:=(scaled_log_slope (N:=N) N2 g t s d i k).sub_const (C/2)
  rw [E] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T HT
  have J:0<jointWilson (N:=N) g (T*t) (T*s) d i k:=(Real.exp_pos _).trans_le (joint_lower N2 g t s T d i k)
  rw [exact_scaled_free_pair,Real.log_mul (Real.exp_pos _).ne' J.ne',Real.log_exp]
  change _=_
  unfold C
  field_simp <;> ring
#print axioms exact_free_pair
#print axioms actual_free_pair_i
#print axioms scaled_free_log_slope
end AdS5CFT4.Localization.SphereBridge
