import AdS5CFT4.Moduli.D3HeatedInfimum
import AdS5CFT4.Moduli.D3BoundaryFluid

/-! A genuine finite-cutoff variational response meets the independently
read Brown–York energy in the CFT vacuum-ball modular kernel. The order of
limits is explicit (mass derivative, then UV). At nonzero mass the hot
surface is not assumed to exist, to be radial or to vary differentiably. -/
noncomputable section
namespace AdS5CFT4.Moduli.HeatBall
open MeasureTheory Set Filter
open scoped Interval Topology

def massParameter (L H : ℝ) := H^4/L^8

theorem black_poincare_lapse {L z : ℝ} (hL : 0<L) (hz : 0<z) (H : ℝ) :
    Black.lapse L H (L^2/z)=(L^2/z^2)*(1-massParameter L H*z^4) := by
  unfold Black.lapse massParameter
  field_simp

/-- Spatial metric in Poincaré radius, using the actual radial coordinate
derivative from the D3 throat. The induced graph has the normal differential
scaled by 1/√(1−μz⁴); this is why the hotter area calibration changes. -/
theorem heated_spatial_pullback {L z : ℝ} (hL : 0<L) (hz : 0<z) (H dxdy dz ez : ℝ)
    (hf : 0<1-massParameter L H*z^4) :
    ((L^2/z)^2/L^2)*dxdy +
      ((-L^2/z^2)*dz)*((-L^2/z^2)*ez)/Black.lapse L H (L^2/z) =
    (L^2/z^2)*(dxdy+dz*ez/(1-massParameter L H*z^4)) := by
  rw [black_poincare_lapse hL hz]
  field_simp [hf.ne']
  <;> ring

theorem genuine_heated_graph_density {L z μ : ℝ} (hL : 0<L) (hz : 0<z) (r : ℝ)
    (hf : 0<1-μ*z^4) (g : BallSpace) :
    r^2*Real.sqrt (cartesianBallGram L z ((Real.sqrt (1-μ*z^4))⁻¹ • g)).det =
      L^3*heatDensity μ r z ‖g‖ := by
  have he := Real.sqrt_pos.mpr hf
  rw [cartesian_graph_jacobian hL hz,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos he]
  unfold heatDensity W
  rw [mul_pow,inv_pow,Real.sq_sqrt hf.le]
  ring

/-- Brown–York energy read from the actual black membrane is linear in the
mass parameter in this radial gauge. -/
theorem energy_mass {L : ℝ} (hL : 0<L) (H G : ℝ) :
    Black.energy L H G = (3*L^3/(16*Real.pi*G))*massParameter L H := by
  unfold Black.energy massParameter
  field_simp
  <;> ring

def edge (R ε : ℝ) := Real.sqrt (R^2-ε^2)
def regulatedS (L G R ε μ : ℝ) :=
  (Real.pi*L^3/G)*heatInf μ (edge R ε) ε (ε/2) (2*R)

/-- Independent 4d conformal-vacuum ball modular Hamiltonian on a
homogeneous energy perturbation. Its local kernel is a boundary QFT
input; the three-dimensional ball integral below is evaluated, not assumed. -/
def modularEnergy (R e : ℝ) :=
  ∫ _ : BallAngle, (∫ r in (0:ℝ)..R, 2*Real.pi*((R^2-r^2)/(2*R))*e*r^2) ∂ballAngularMeasure

theorem modularIntegral {R : ℝ} (hR : 0<R) (e : ℝ) : modularEnergy R e = 8*Real.pi^2*R^4*e/15 := by
  rw [modularEnergy,integral_const,ball_angular_area,smul_eq_mul]
  have hi : (fun r : ℝ ↦ 2*Real.pi*((R^2-r^2)/(2*R))*e*r^2) =
    fun r ↦ (Real.pi*e/R)*(R^2*r^2-r^4) := by funext r; ring
  have h2 : IntervalIntegrable (fun r : ℝ ↦ R^2*r^2) volume 0 R :=
    (show Continuous (fun r : ℝ ↦ R^2*r^2) by fun_prop).intervalIntegrable ..
  have h4 : IntervalIntegrable (fun r : ℝ ↦ r^4) volume 0 R :=
    (show Continuous (fun r : ℝ ↦ r^4) by fun_prop).intervalIntegrable ..
  rw [hi,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub h2 h4,
    intervalIntegral.integral_const_mul,integral_pow,integral_pow]
  norm_num
  field_simp
  <;> ring

theorem edge_S {R ε : ℝ} (hR : 0<R) (hε : 0<ε) (heR : ε<R) : S (edge R ε) ε=R := by
  have hi : 0≤R^2-ε^2 := sub_nonneg.mpr (pow_le_pow_left₀ hε.le heR.le _)
  unfold edge S
  rw [Real.sq_sqrt hi,sub_add_cancel,Real.sqrt_sq hR.le]

theorem regulated_variational_slope {R ε : ℝ} (hR : 0<R) (hε : 0<ε) (heR : ε<R) (L G : ℝ) :
    Tendsto (fun μ : ℝ ↦ (regulatedS L G R ε μ-regulatedS L G R ε 0)/μ) (𝓝[>] 0)
      (𝓝 ((Real.pi*L^3/G)*(edge R ε)^5/(10*R))) := by
  have hb := Real.sqrt_nonneg (R^2-ε^2)
  have H := mass_derivative_inf (b:=edge R ε) hb hε (by positivity : 0<ε/2)
    (by linarith : ε/2≤ε) (show S (edge R ε) ε≤2*R by rw [edge_S hR hε heR]; linarith)
  have h := (tendsto_const_nhds (x:=Real.pi*L^3/G)).mul H
  unfold P1 at h
  rw [edge_S hR hε heR] at h
  convert h using 2
  · unfold regulatedS
    ring
  · ring

/-- Thermal one-sided first law. ε→0 is taken *after* the true
nonradial infimum derivative. Slab ε/2 ≤ z ≤ 2R; positive profiles
and fixed cutoff anchoring; no joint exchange of limits is asserted. -/
theorem thermal_ball_first_law {R : ℝ} (hR : 0<R) (L G : ℝ) :
    Tendsto (fun ε : ℝ ↦ limUnder (𝓝[>] (0:ℝ))
      (fun μ : ℝ ↦ (regulatedS L G R ε μ-regulatedS L G R ε 0)/μ))
      (𝓝[>] 0) (𝓝 (modularEnergy R (3*L^3/(16*Real.pi*G)))) := by
  rw [modularIntegral hR]
  have he : ContinuousAt (fun ε : ℝ ↦ (Real.pi*L^3/G)*(edge R ε)^5/(10*R)) 0 := by
    unfold edge
    fun_prop
  have eq : (fun ε : ℝ ↦ limUnder (𝓝[>] (0:ℝ))
      (fun μ : ℝ ↦ (regulatedS L G R ε μ-regulatedS L G R ε 0)/μ)) =ᶠ[𝓝[>] 0]
    (fun ε : ℝ ↦ (Real.pi*L^3/G)*(edge R ε)^5/(10*R)) := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with ε hε heR
    exact (regulated_variational_slope hR hε heR _ _).limUnder_eq
  apply Filter.Tendsto.congr' eq.symm
  convert (he.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto using 2
  simp [edge,Real.sqrt_sq hR.le]
  field_simp
  <;> ring

#print axioms heated_spatial_pullback
#print axioms thermal_ball_first_law
end AdS5CFT4.Moduli.HeatBall
