import AdS5CFT4.Localization.JanusSphere
import AdS5CFT4.Localization.TTStarRadialMeasure
/-! Actual complex-width radial moments of the two-coupling Janus
sphere Gaussian on the true finite SU(N) tracefree Hermitian space.
Control every polynomial insertion by a true positive Gaussian
envelope on a neighborhood of the original mixed width. -/
open MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.JanusRadialCorrelation
open JanusGaugeFrame TTStarRadialMeasure

def integrand{N:ℕ}(k:ℕ)(b:ℂ)(u:SU N):ℂ:=
  ((‖u‖^2:ℝ):ℂ)^k*Complex.exp (-b*((‖u‖^2:ℝ):ℂ))
def moment(N k:ℕ)(b:ℂ):ℂ:=∫u:SU N,integrand k b u
lemma moment_zero(N:ℕ)(b:ℂ):moment N 0 b=Z N b:=by
  simp [moment,integrand,Z]
theorem integrand_norm{N:ℕ}(k:ℕ)(b:ℂ)(u:SU N):
    ‖integrand k b u‖=‖u‖^(2*k)*exp (-b.re*‖u‖^2):=by
  rw [integrand,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    Complex.norm_exp,←pow_mul]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
lemma integrand_meas{N:ℕ}(k:ℕ)(b:ℂ):AEStronglyMeasurable (integrand (N:=N) k b) volume:=by
  apply Continuous.aestronglyMeasurable
  unfold integrand
  fun_prop
theorem moment_integrable{N:ℕ}(N0:1<N)(k:ℕ){b:ℂ}(B:0<b.re):
    Integrable (integrand (N:=N) k b) volume:=by
  apply (raw_integrable N0 k B).mono' (integrand_meas _ _)
  filter_upwards with u
  rw [integrand_norm]
lemma envelope_bound{N:ℕ}(k:ℕ)(b:ℂ)(y:ℝ)(Y:y≤b.re)(u:SU N):
    ‖integrand k b u‖≤‖u‖^(2*k)*exp (-y*‖u‖^2):=by
  rw [integrand_norm]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr Y) (sq_nonneg ‖u‖)])) (by positivity)
lemma integrand_D{N:ℕ}(k:ℕ)(b:ℂ)(u:SU N):
    HasDerivAt (fun z:ℂ↦integrand k z u) (-integrand (k+1) b u) b:=by
  let c:ℂ:=((‖u‖^2:ℝ):ℂ)
  have H:=(((hasDerivAt_id b).mul_const (-c)).cexp).const_mul (c^k)
  convert H using 1
  · funext v;unfold integrand;dsimp [c];ring_nf
  · unfold integrand;dsimp [c];rw [pow_succ];ring
theorem moment_D{N:ℕ}(N0:1<N)(k:ℕ){b:ℂ}(B:0<b.re):
    HasDerivAt (moment N k) (-moment N (k+1) b) b:=by
  let s:Set ℂ:={z|b.re/2<z.re}
  have L:0<b.re/2:=by positivity
  have S:s∈𝓝 b:=(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp [s];linarith)
  have H:∀ᵐ u:SU N ∂volume,∀z∈s,‖-integrand (k+1) z u‖≤
      ‖u‖^(2*(k+1))*exp (-(b.re/2)*‖u‖^2):=by
    filter_upwards with u
    intro z Z
    rw [norm_neg]
    exact envelope_bound _ _ _ Z.le _
  have D:HasDerivAt (fun z:ℂ↦∫u:SU N,integrand k z u)
      (∫u:SU N,-integrand (k+1) b u) b:=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=fun z u↦integrand k z u) (F':=fun z u↦-integrand (k+1) z u) S
      (Eventually.of_forall (fun z↦integrand_meas _ _)) (moment_integrable N0 k B)
      ((moment_integrable N0 (k+1) B).neg.aestronglyMeasurable) H
      (raw_integrable N0 (k+1) L) (Eventually.of_forall (fun u z _↦integrand_D k z u))).2
  rw [integral_neg] at D
  exact D
#print axioms moment_integrable
#print axioms moment_D
end AdS5CFT4.Localization.JanusRadialCorrelation
