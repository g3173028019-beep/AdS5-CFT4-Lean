import AdS5CFT4.Gauge.FreeCurrentRadialVariance
import AdS5CFT4.Gauge.FreeCurrentModeVelocity
import AdS5CFT4.Gauge.FreeThermalPeakMatch
import AdS5CFT4.Protected.RCurrentNormalization
/-! Free massless charged oscillator number/current variance and
the actual collisionless linearized source response. The source
couples to the unit SO(2) generator, not the half-normalized one.
The kinetic equation is the collisionless minimal-source input;
the damping γ>0 only implements switch-on and the δ spectral
measure, rather than an interacting scattering time. -/
noncomputable section
namespace AdS5CFT4.Gauge.FreeCurrent
open Real MeasureTheory Set Filter
open scoped Topology BigOperators
open AdS5CFT4.Protected.Witten.RCurrent (charge generator_index)
open FreeThermal (occupation fluctuation occupation_d regulatedPeak peak_area peak_tail_limit)

def radialCharge(k:ℝ):ℝ:=∫p in Ioi (0:ℝ),
   2*variance2 false k p+2*(∑i:Fin 4,(charge i)^2)*variance2 true k p
theorem charge_radial_value{k:ℝ}(h:0<k):radialCharge k=π^2/k^2:=by
  have B:IntegrableOn (variance2 false k) (Ioi 0):=(physical_variance_moment false h).1
  have F:IntegrableOn (variance2 true k) (Ioi 0):=(physical_variance_moment true h).1
  unfold radialCharge
  rw [integral_add (B.const_mul _) (F.const_mul _),integral_const_mul,integral_const_mul,
    boson_number_mass h,fermion_number_mass h,generator_index];ring
def chargeSusceptibility(n:ℕ)(T:ℝ):ℝ:=(n:ℝ)*4*π/(2*π)^3*radialCharge T⁻¹
def currentSusceptibility(n:ℕ)(T:ℝ):ℝ:=(n:ℝ)*angularNumber/(2*π)^3*radialCharge T⁻¹
theorem true_susceptibilities(n:ℕ){T:ℝ}(hT:0<T):
    chargeSusceptibility n T=(n:ℝ)*T^2/2∧
    currentSusceptibility n T=(n:ℝ)*T^2/6∧
    currentSusceptibility n T=chargeSusceptibility n T/3:=by
  unfold chargeSusceptibility currentSusceptibility
  rw [charge_radial_value (inv_pos.mpr hT),angular_z_mass]
  norm_num
  constructor
  · field_simp [pi_ne_zero,hT.ne'] <;>ring
  · constructor <;>field_simp [pi_ne_zero,hT.ne'] <;>ring

/-- True derivative of one original mode's Gibbs distribution under
p_z→p_z+s in momentum space, E(s)=sqrt(p_perp²+(p_z+s)²).
This is the source gradient in the collisionless kinetic equation. -/
def energyPath(x y z s:ℝ):ℝ:=sqrt (x^2+y^2+(z+s)^2)
theorem energy_path_jet{x y z:ℝ}(h:0<x^2+y^2+z^2):
    HasDerivAt (energyPath x y z) (z/sqrt (x^2+y^2+z^2)) 0:=by
  have U:HasDerivAt (fun s:ℝ=>z+s) 1 0:=(hasDerivAt_id' (0:ℝ)).const_add z
  have D:HasDerivAt (fun s:ℝ=>x^2+y^2+(z+s)^2) (2*z) 0:=by
    apply ((U.pow 2).const_add (x^2+y^2)).congr_deriv
    norm_num
  have N:x^2+y^2+(z+(0:ℝ))^2≠0:=by simpa only [add_zero] using h.ne'
  have J:=D.sqrt N
  apply J.congr_deriv
  simp only [add_zero]
  field_simp [sqrt_ne_zero'.mpr h] <;>ring
theorem actual_force_gradient(F:Bool){k x y z:ℝ}(hk:0<k)
    (h:0<x^2+y^2+z^2):
    HasDerivAt (fun s:ℝ=>occupation F k (energyPath x y z s))
      (-k*fluctuation F k (sqrt (x^2+y^2+z^2))*(z/sqrt (x^2+y^2+z^2))) 0:=by
  have A:energyPath x y z 0=sqrt (x^2+y^2+z^2):=by simp [energyPath]
  have J:HasDerivAt (occupation F k)
       (-k*fluctuation F k (sqrt (x^2+y^2+z^2))) (energyPath x y z 0):=by
    rw [A];exact occupation_d F hk (sqrt_pos.2 h)
  exact J.comp 0 (energy_path_jet h)
def adiabaticShift(γ Ω source:ℝ):ℂ:=(source:ℂ)/((γ:ℂ)-Complex.I*Ω)
theorem actual_collisionless_mode{γ:ℝ}(hγ:0<γ)(Ω source:ℝ):
    ((γ:ℂ)-Complex.I*Ω)*adiabaticShift γ Ω source=source:=by
  have H:(γ:ℂ)-Complex.I*Ω≠0:=by
    intro H;have Z:=congrArg Complex.re H;norm_num at Z;exact hγ.ne' Z
  unfold adiabaticShift;field_simp [H]
def diagonalSigma(n:ℕ)(T γ Ω:ℝ):ℂ:=adiabaticShift γ Ω (currentSusceptibility n T)
theorem actual_sigma_real(n:ℕ)(T:ℝ){γ:ℝ}(hγ:0<γ)(Ω:ℝ):
    (diagonalSigma n T γ Ω).re=regulatedPeak (currentSusceptibility n T) γ Ω:=by
  unfold diagonalSigma adiabaticShift regulatedPeak
  simp [Complex.div_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  ring
theorem actual_delta_weight(n:ℕ){T γ:ℝ}(hT:0<T)(hγ:0<γ):
    (∫Ω in Ioi (0:ℝ),(diagonalSigma n T γ Ω).re)=π*(n:ℝ)*T^2/12:=by
  simp_rw [actual_sigma_real n T hγ]
  have H:=peak_area hγ (currentSusceptibility n T)
  rw [(true_susceptibilities n hT).2.1] at H
  have P:π≠0:=pi_ne_zero
  calc _=π/2*((2/π)*(∫Ω in Ioi (0:ℝ),regulatedPeak (currentSusceptibility n T) γ Ω)):=by
        field_simp [P] <;>ring
    _=_:=by rw [peak_area hγ,(true_susceptibilities n hT).2.1];ring
theorem actual_tail_vanish(n:ℕ)(T:ℝ){a:ℝ}(ha:0<a):
    Tendsto (fun q:ℝ=>(2/π)*(∫Ω in Ioi a,(diagonalSigma n T (1/q) Ω).re)) atTop (𝓝 0):=by
  apply (peak_tail_limit ha (currentSusceptibility n T)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  simp_rw [actual_sigma_real n T (one_div_pos.mpr hq)]
#print axioms true_susceptibilities
#print axioms actual_force_gradient
#print axioms actual_delta_weight
#print axioms actual_tail_vanish
end AdS5CFT4.Gauge.FreeCurrent
