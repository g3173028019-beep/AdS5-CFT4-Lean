import AdS5CFT4.Gauge.CylinderSphaleronMatrix
/-! Original finite-colour SU(2) Yang–Mills trace (2/g²) over the
physical S³ volume 2π²R³, as in the already verified PWMM action.
No new mechanical potential is postulated. All six scalar and
fermion fields are zero. We derive the one-coordinate sphaleron
and its true negative direction, not the full unstable spectrum. -/
noncomputable section
namespace AdS5CFT4.Gauge.CylinderSphaleron
open Real Complex Matrix
open scoped Matrix
def trSq(A:M):ℂ:=(A*A).trace
theorem actual_trace_sq(c:ℝ)(i:Fin 3):trSq ((c:ℂ) • J i)=2*(c:ℂ)^2:=by
  unfold trSq
  rw [smul_mul_smul,gen_square,Matrix.trace_smul]
  norm_num [smul_eq_mul]
  ring
theorem electric_sum(R v:ℝ):
    (∑i:Fin 3,trSq (E R v i)).re=6*v^2/R^2:=by
  unfold E X
  simp_rw [actual_trace_sq]
  simp [Fin.sum_univ_three,pow_two,Complex.mul_re]
  ring
theorem magnetic_sum(R f:ℝ)(hr:R≠0):
    (∑i:Fin 3,trSq (B R f i)).re=24*f^2*(f-1)^2/R^4:=by
  simp_rw [magnetic_read R f hr,actual_trace_sq]
  simp only [←Complex.ofReal_pow,←Complex.ofReal_ofNat,←Complex.ofReal_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Complex.ofReal_natCast,Complex.ofReal_re]
  ring
def spatialVolume(R:ℝ):ℝ:=2*π^2*R^3
def lagrangian(R g f v:ℝ):ℝ:=(2/g^2)*spatialVolume R*
  ((∑i:Fin 3,trSq (E R v i)).re-(∑i:Fin 3,trSq (B R f i)).re)/2
def energy(R g f v:ℝ):ℝ:=(2/g^2)*spatialVolume R*
  ((∑i:Fin 3,trSq (E R v i)).re+(∑i:Fin 3,trSq (B R f i)).re)/2
def inertia(R g:ℝ):ℝ:=12*π^2*R/g^2
def potential(R g f:ℝ):ℝ:=48*π^2/(g^2*R)*f^2*(f-1)^2
theorem actual_action(R g f v:ℝ)(hr:R≠0)(hg:g≠0):
    lagrangian R g f v=inertia R g*v^2-potential R g f∧
    energy R g f v=inertia R g*v^2+potential R g f:=by
  unfold lagrangian energy spatialVolume inertia potential
  rw [electric_sum,magnetic_sum R f hr]
  constructor <;>field_simp [hr,hg] <;>ring
theorem potential_jet(R g f:ℝ):HasDerivAt (potential R g)
    (96*π^2/(g^2*R)*f*(f-1)*(2*f-1)) f:=by
  have H:=((((hasDerivAt_pow 2 f).mul (((hasDerivAt_id' f).sub_const 1).pow 2))).const_mul (48*π^2/(g^2*R)))
  convert H using 1
  · funext x;unfold potential;simp [Pi.mul_apply,Pi.pow_apply];ring
  · simp [id,Pi.mul_apply,Pi.pow_apply];ring
def force(R g f:ℝ):ℝ:=96*π^2/(g^2*R)*f*(f-1)*(2*f-1)
theorem sphaleron_stationary {R g:ℝ}(hr:R≠0)(hg:g≠0):
    force R g (1/2)=0∧energy R g (1/2) 0=3*π^2/(g^2*R):=by
  rw [(actual_action R g (1/2) 0 hr hg).2]
  constructor <;>simp [force,potential,inertia] <;>ring
theorem sphaleron_hessian(R g:ℝ):
    HasDerivAt (force R g) (-48*π^2/(g^2*R)) (1/2):=by
  have F:=hasDerivAt_id' (1/2:ℝ)
  have H:=((F.mul (F.sub_const 1)).mul ((F.const_mul 2).sub_const 1)).const_mul (96*π^2/(g^2*R))
  convert H using 1
  · funext x;unfold force;simp [Pi.mul_apply];ring
  · norm_num [Pi.mul_apply] <;>ring
theorem negative_direction {R g:ℝ}(hr:0<R)(hg:g≠0):
    -48*π^2/(g^2*R)<0:=by
  have Hg:0<g^2:=sq_pos_of_ne_zero hg
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num:(-48:ℝ)<0) (sq_pos_of_pos pi_pos)) (mul_pos Hg hr)
theorem true_barrier(R g f:ℝ)(hr:0<R)(hg:g≠0)(hf:0≤f)(h1:f≤1):
    potential R g f≤3*π^2/(g^2*R):=by
  have C:0≤48*π^2/(g^2*R):=by positivity
  have U:0≤f*(1-f):=mul_nonneg hf (sub_nonneg.mpr h1)
  have V:f*(1-f)≤1/4:=by nlinarith [sq_nonneg (f-1/2)]
  have W:f^2*(f-1)^2≤1/16:=by nlinarith [mul_nonneg (sub_nonneg.mpr V) (add_nonneg U (show (0:ℝ)≤1/4 by norm_num))]
  unfold potential
  calc
    _= (48*π^2/(g^2*R))*(f^2*(f-1)^2):=by ring
    _≤ (48*π^2/(g^2*R))*(1/16):=mul_le_mul_of_nonneg_left W C
    _=_:=by ring
def omegaSq(R g:ℝ):ℝ:=(-48*π^2/(g^2*R))/(2*inertia R g)
theorem unstable_mode_squared {R g:ℝ}(hr:R≠0)(hg:g≠0):
    omegaSq R g= -2/R^2:=by
  unfold omegaSq inertia
  field_simp [hr,hg,pi_ne_zero] <;>ring
#print axioms actual_action
#print axioms sphaleron_stationary
#print axioms sphaleron_hessian
#print axioms true_barrier
#print axioms unstable_mode_squared
end AdS5CFT4.Gauge.CylinderSphaleron
