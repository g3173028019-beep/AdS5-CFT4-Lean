import AdS5CFT4.Gauge.RindlerBoundaryReadout
import AdS5CFT4.Gauge.RindlerBoseIntegrable
import AdS5CFT4.Gauge.RindlerCotangent
/-! Selected free massless boundary scalar, actual positive and
negative spectral densities at the same H³ point. The sum of the
two absolutely integrable Laplace transforms reproduces the
independent flat-vacuum primary correlator throughout nonzero-real-time
points of the open thermal strip. Bose detailed balance has the
genuine geometric temperature. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Complex Real Set MeasureTheory
def βboost:ℝ:=2*Real.pi
theorem βboost_pos:0<βboost:=by unfold βboost;positivity
def thermalKernel(w:ℂ)(p:ℝ):ℂ:=boseLaplace w βboost p+boseLaplace ((βboost:ℂ)-w) βboost p
def thermalIntegral(w:ℂ):ℂ:=∫p in Ioi (0:ℝ),thermalKernel w p
theorem actual_thermal_image_sum {w:ℂ}(wp:0<w.re)(wq:w.re<βboost):
    HasSum (fun n:ℤ=>1/(w+(βboost:ℂ)*n)^2) (thermalIntegral w):=by
  have Q:0<((βboost:ℂ)-w).re:=by simpa using sub_pos.mpr wq
  have A:=exact_bose_images wp βboost_pos
  have B:=exact_bose_images Q βboost_pos
  have N:HasSum (fun n:ℕ=>1/(w+(βboost:ℂ)*(-(n+1:ℤ):ℤ))^2)
      (∫p in Ioi (0:ℝ),boseLaplace ((βboost:ℂ)-w) βboost p):=by
    convert B using 1
    funext n
    unfold shift
    push_cast
    rw [show w+(βboost:ℂ)*(-(n+1:ℂ))= -((βboost:ℂ)-w+(βboost:ℂ)*n) by ring,neg_sq]
  unfold thermalIntegral thermalKernel
  rw [integral_add (bose_integrable wp βboost_pos) (bose_integrable Q βboost_pos)]
  exact HasSum.of_nat_of_neg_add_one A N
theorem real_time_positive {L:ℝ}(lp:0<L){z:ℂ}(Z:z∈strip)(zr:0<z.re):
    freeScalar L z=(1/(4*(Real.pi:ℂ)^2*(L:ℂ)^2))*thermalIntegral (I*z):=by
  let w:=I*z
  have W:0<w.re:=by unfold w;simp [Complex.mul_re];exact Z.2
  have W':w.re<βboost:=by unfold w βboost;simp [Complex.mul_re];linarith [Z.1]
  have Wi:0<w.im:=by unfold w;simp [Complex.mul_im];exact zr
  have A:=actual_thermal_image_sum W W'
  have S:=image_identity Wi
  have S':(∑'n:ℤ,1/(w+(βboost:ℂ)*n)^2)=1/(4*(Complex.sin (w/2))^2):=by
    simpa only [βboost,Complex.ofReal_mul,Complex.ofReal_ofNat] using S
  have E:thermalIntegral w=1/(4*(Complex.sin (w/2))^2):=A.tsum_eq.symm.trans S'
  have K:1-Complex.cosh z=2*(Complex.sin (w/2))^2:=by
    have C:Complex.cos w=Complex.cosh z:=by unfold w;rw [mul_comm,Complex.cos_mul_I]
    have D:=Complex.cos_two_mul' (w/2)
    rw [show 2*(w/2)=w by ring,C] at D
    linear_combination -D-Complex.sin_sq_add_cos_sq (w/2)
  rw [freeScalar,primary_one (Complex.slitPlane_ne_zero (chord_slit (by norm_num) Z)),chord,Complex.ofReal_one,K]
  change _=1/(4*(Real.pi:ℂ)^2*(L:ℂ)^2)*thermalIntegral w
  rw [E]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  norm_num
  ring
theorem thermal_integral_reflect(w:ℂ):thermalIntegral ((βboost:ℂ)-w)=thermalIntegral w:=by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro p hp
  unfold thermalKernel
  rw [sub_sub_cancel]
  ring
theorem negative_real_time {L:ℝ}(lp:0<L){z:ℂ}(Z:z∈strip)(zr:z.re<0):
    freeScalar L z=(1/(4*(Real.pi:ℂ)^2*(L:ℂ)^2))*thermalIntegral (I*z):=by
  have H: -z-period∈strip:=strip_reversal Z
  have P:0<(-z-period).re:=by simp [period,Complex.mul_re];exact zr
  have E:=real_time_positive lp H P
  rw [free_thermal_reflect] at E
  have K:I*(-z-period)=(βboost:ℂ)-I*z:=by
    unfold period βboost
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [K,thermal_integral_reflect] at E
  exact E
def positiveDensity(p:ℝ):ℝ:=p/(1-Real.exp (-βboost*p))
def negativeDensity(p:ℝ):ℝ:=Real.exp (-βboost*p)*positiveDensity p
theorem detailed_balance {p:ℝ}(P:0<p):
    0<positiveDensity p ∧ 0<negativeDensity p ∧ negativeDensity p/positiveDensity p=Real.exp (-βboost*p):=by
  have B:0<positiveDensity p:=div_pos P (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [βboost_pos])))
  exact ⟨B,mul_pos (Real.exp_pos _) B,by unfold negativeDensity;field_simp [B.ne']⟩
theorem true_thermal_weights (w:ℂ)(p:ℝ):
    thermalKernel w p=(positiveDensity p:ℂ)*Complex.exp (-w*(p:ℂ))+
      (negativeDensity p:ℂ)*Complex.exp (w*(p:ℂ)):=by
  unfold thermalKernel boseLaplace laplaceMode expMode positiveDensity negativeDensity
  have D:Complex.exp (-(βboost:ℂ)*(p:ℂ))=(Real.exp (-βboost*p):ℂ):=by push_cast;rfl
  rw [show -((βboost:ℂ)-w)*(p:ℂ)=-(βboost:ℂ)*(p:ℂ)+w*(p:ℂ) by ring,Complex.exp_add,D]
  unfold positiveDensity
  push_cast
  simp only [div_eq_mul_inv]
  ring
#print axioms real_time_positive
#print axioms negative_real_time
#print axioms true_thermal_weights
#print axioms detailed_balance
end AdS5CFT4.Gauge.Rindler
