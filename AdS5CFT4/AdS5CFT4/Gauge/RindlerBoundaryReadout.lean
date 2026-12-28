import AdS5CFT4.Gauge.RindlerStripKMS
/-! The actual boundary-primary Weyl weight from the independent
flat interval. This provides an absolute selected free scalar
normalization and its Euclidean time response at coincident H³
position. The flat CFT vacuum two-point law with coefficient C
is an explicit physical input. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Complex Set
def WeylCorr(C Δ L h:ℝ)(z:ℂ):ℂ:=(C:ℂ)*Complex.exp (-(Δ:ℂ)*Complex.log (2*(L:ℂ)^2))*primary Δ h z
theorem primary_spacelike (Δ h t:ℝ)(P:0<h-Real.cosh t):
    primary Δ h (t:ℂ)=((Real.exp (-Δ*Real.log (h-Real.cosh t)):ℝ):ℂ):=by
  have E:chord h (t:ℂ)=((h-Real.cosh t:ℝ):ℂ):=by unfold chord;push_cast;rfl
  unfold primary
  rw [E,←Complex.ofReal_log P.le]
  push_cast
  rfl
theorem exact_spacelike_Weyl {L:ℝ}(lp:0<L)(Δ t s y z T S Y Z:ℝ)
    (P:0<hInvariant s y z S Y Z-Real.cosh ((t-T)/L)):
    Real.exp (Δ*Real.log (rho s*rho S/L^2))*Real.exp (-Δ*Real.log (flatInterval L t s y z T S Y Z))=
      Real.exp (-Δ*Real.log (2*L^2))*Real.exp (-Δ*Real.log (hInvariant s y z S Y Z-Real.cosh ((t-T)/L))):=by
  have r1:0<rho s:=Real.exp_pos _
  have r2:0<rho S:=Real.exp_pos _
  have q:0<L^2:=sq_pos_of_pos lp
  rw [exact_flat_interval,Real.log_div (mul_ne_zero r1.ne' r2.ne') q.ne',
    Real.log_mul r1.ne' r2.ne',Real.log_mul (mul_ne_zero (mul_ne_zero two_ne_zero r1.ne') r2.ne') P.ne',
    Real.log_mul (mul_ne_zero two_ne_zero r1.ne') r2.ne',
    Real.log_mul two_ne_zero r1.ne',Real.log_mul two_ne_zero q.ne']
  rw [←Real.exp_add,←Real.exp_add]
  congr 1
  ring
theorem primary_one {h:ℝ}{z:ℂ}(A:chord h z≠0):primary 1 h z=(chord h z)⁻¹:=by
  unfold primary
  rw [Complex.ofReal_one,neg_one_mul,Complex.exp_neg,Complex.exp_log A]
def freeScalar(L:ℝ)(z:ℂ):ℂ:=((1:ℂ)/(8*(Real.pi:ℂ)^2*(L:ℂ)^2))*primary 1 1 z
theorem free_euclidean {L θ:ℝ}(lp:0<L)(hp:0<θ)(hq:θ<2*Real.pi):
    freeScalar L (-(θ:ℂ)*I)=((1/(16*Real.pi^2*L^2*(Real.sin (θ/2))^2):ℝ):ℂ):=by
  have S:0<Real.sin (θ/2):=Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have Z:-(θ:ℂ)*I∈strip:=by
    change -2*Real.pi< (-(θ:ℂ)*I).im ∧ (-(θ:ℂ)*I).im<0
    simp [Complex.mul_im,hp,hq]
  rw [freeScalar,primary_one (Complex.slitPlane_ne_zero (chord_slit (by norm_num) Z))]
  unfold chord
  rw [Complex.cosh_mul_I,Complex.cos_neg,←Complex.ofReal_cos]
  have D:1-Real.cos θ=2*(Real.sin (θ/2))^2:=by
    have E:=Real.cos_two_mul' (θ/2)
    rw [show 2*(θ/2)=θ by ring] at E
    linarith [Real.sin_sq_add_cos_sq (θ/2)]
  have D':(1:ℂ)-(Real.cos θ:ℂ)=2*(Real.sin (θ/2):ℂ)^2:=by exact_mod_cast D
  rw [Complex.ofReal_one,D']
  push_cast
  field_simp [(Complex.ofReal_ne_zero.mpr S.ne'),(Complex.ofReal_ne_zero.mpr lp.ne'),(Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)] <;>ring
theorem free_thermal_reflect (L:ℝ)(z:ℂ):freeScalar L (-z-period)=freeScalar L z:=by
  unfold freeScalar
  rw [exact_KMS_reflection 1 1 (-z),neg_neg]
#print axioms exact_spacelike_Weyl
#print axioms free_euclidean
end AdS5CFT4.Gauge.Rindler
