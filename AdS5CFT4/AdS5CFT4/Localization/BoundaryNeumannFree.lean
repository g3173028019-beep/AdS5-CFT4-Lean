import AdS5CFT4.Localization.BoundaryNeumannMeasure
/-! The physical boundary free energy is the difference of actual
hemisphere and half the sphere logarithms at the same coupling.
The positive variance parameter sigma is gYM/(sqrt(8) pi);
the full sphere variance is sigma^2/2.  Uses precisely the measure
of arXiv:2010.14520 (5.3),(5.6),(5.23), with no boundary degrees of
freedom added, and U(N) rather than SU(N). -/
open MeasureTheory Matrix Finset Real
noncomputable section
namespace AdS5CFT4.Localization.BoundaryNeumann
def sphereDensity {n:ℕ}(σ:ℝ)(x:cartan n):ℝ:=
  exp (-(halfsq x)/σ^2)*weylWeight x
def spherePartition (n:ℕ)(σ:ℝ):ℝ:=(∫ x:cartan n,sphereDensity σ x)/(n.factorial:ℝ)
theorem sphereScale {n:ℕ}{σ:ℝ}(S:σ≠0)(x:cartan n):
    sphereDensity σ (σ•x)=σ^(2*n.choose 2)*(gweight x*weylWeight x):=by
  unfold sphereDensity weylWeight
  rw [halfsq_scale,det_scale,mul_pow,←pow_mul]
  have H:-(σ^2*halfsq x)/σ^2=-(halfsq x):=by field_simp
  rw [H,Nat.mul_comm (n.choose 2)];unfold gweight;ring
theorem sphere_exact (n:ℕ){σ:ℝ}(S:0<σ):
    spherePartition n σ=σ^n*σ^(2*n.choose 2)*sqrtTwoPi^n*normProduct n:=by
  have V:=Measure.integral_comp_inv_smul_of_nonneg (volume:Measure (cartan n))
    (sphereDensity (n:=n) σ) (inv_nonneg.mpr S.le)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,inv_inv] at V
  simp_rw [sphereScale S.ne',integral_const_mul] at V
  rw [volumeUnit,show (∫x:cartan n,weylWeight x ∂gaussianCartan n)=partition n by
    simp [partition,sourceIntegral,sourceWeight],partition_exact] at V
  unfold spherePartition
  rw [show (∫x:cartan n,sphereDensity σ x)=σ^n*(σ^(2*n.choose 2)*(sqrtTwoPi^n*(↑n.factorial*normProduct n))) by rw [V,inv_pow,smul_eq_mul];field_simp]
  field_simp [show (n.factorial:ℝ)≠0 by exact_mod_cast n.factorial_ne_zero]
def sphereWidth (σ:ℝ):ℝ:=σ/sqrt 2
def boundaryF (n:ℕ)(σ:ℝ):ℝ:=
  -log (rawPartition n σ (2*π))+log (spherePartition n (sphereWidth σ))/2
def couplingSq (σ:ℝ):ℝ:=8*π^2*σ^2
theorem widthPos {σ:ℝ}(S:0<σ):0<sphereWidth σ:=by unfold sphereWidth;positivity
theorem sqtp_log:log sqrtTwoPi=log (2*π)/2:=by unfold sqrtTwoPi;rw [log_sqrt (by positivity)]
theorem degree (n:ℕ):((n.choose 2:ℕ):ℝ)=(n:ℝ)*((n:ℝ)-1)/2:=by
  induction n with
  |zero=>simp
  |succ n IH=>rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,IH];push_cast;ring
theorem boundary_exact (n:ℕ){σ:ℝ}(S:0<σ):
    boundaryF n σ= -couplingSq σ*(n:ℝ)*((n:ℝ)^2-1)/48 -
       (n:ℝ)^2/4*log (couplingSq σ)+(n:ℝ)/4*log (2*π)-log (normProduct n)/2:=by
  have W:=widthPos S
  have P:0<2*π:=by positivity
  have Q:=sqtpPos
  have G:=normProduct_pos n
  unfold boundaryF couplingSq
  rw [original_partition n S,sphere_exact n W]
  rw [log_mul (by positivity) G.ne',log_mul (by positivity) (pow_ne_zero _ (mul_pos P S).ne'),
      log_mul (by positivity) (exp_ne_zero _),log_mul (by positivity) (pow_ne_zero _ Q.ne'),
      log_mul (pow_ne_zero _ S.ne') (pow_ne_zero _ S.ne'),
      log_mul (by positivity) G.ne',log_mul (by positivity) (pow_ne_zero _ Q.ne'),
      log_mul (pow_ne_zero _ W.ne') (pow_ne_zero _ W.ne')]
  simp_rw [log_pow,log_exp,degree,log_mul P.ne' S.ne',sqtp_log]
  unfold sphereWidth
  rw [log_div S.ne' (by positivity),log_sqrt (by norm_num)]
  have L:log (8*π^2*σ^2)=3*log 2+2*log π+2*log σ:=by
    rw [log_mul (by positivity) (pow_ne_zero _ S.ne'),
      log_mul (by norm_num) (pow_ne_zero _ pi_ne_zero),log_pow,log_pow,
      show (8:ℝ)=2^3 by norm_num,log_pow]
    push_cast;ring
  rw [L,log_mul (by norm_num) pi_ne_zero]
  push_cast
  simp_rw [degree]
  ring
theorem originalIntegrable (n:ℕ){σ:ℝ}(S:0<σ)(t:ℝ):
    Integrable (rawDensity (n:=n) σ t) volume:=by
  rw [←integrable_comp_smul_iff volume (rawDensity (n:=n) σ t) S.ne']
  simp_rw [rawScale S.ne']
  exact (volumeI _ (pairI _)).const_mul _
theorem sphereIntegrable (n:ℕ){σ:ℝ}(S:0<σ):
    Integrable (sphereDensity (n:=n) σ) volume:=by
  rw [←integrable_comp_smul_iff volume (sphereDensity (n:=n) σ) S.ne']
  simp_rw [sphereScale S.ne']
  apply Integrable.const_mul
  apply volumeI
  rw [show weylWeight (N:=n)=sourceWeight 0 by funext x;simp [sourceWeight]]
  exact integrable_sourceWeight (0:cartan n)
#print axioms originalIntegrable
#print axioms sphereIntegrable
#print axioms sphere_exact
#print axioms boundary_exact
end AdS5CFT4.Localization.BoundaryNeumann
