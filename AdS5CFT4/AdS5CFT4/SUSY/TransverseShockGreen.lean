import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The unit-source shock-wave Green kernel on H³ of unit curvature
In proper geodesic radius the volume is 4π sinh²ρ dρ. The transverse
operator is −Δ_H³+3 (bulk AdS₅). We compute the conserved-area-weighted
normal derivative, including its singular endpoint flux, and the actual
weak unit-source identity, independently of any CFT conformal block. -/
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.ShockH3

def decay (r:ℝ):=exp (-2*r)
def green (r:ℝ):=decay r/(4*π*sinh r)
def area (r:ℝ):=4*π*sinh r^2
/-- Smooth continuation of area times the radial derivative (not of the kernel). -/
def flux (r:ℝ):= -decay r*(2*sinh r+cosh r)
def mass (r:ℝ):=3*decay r*sinh r

theorem decay_deriv (r:ℝ):HasDerivAt decay (-2*decay r) r:=by
  unfold decay;convert (((hasDerivAt_id r).const_mul (-2)).exp) using 1 <;>simp <;>ring
theorem green_pos {r:ℝ}(p:0<r):0<green r:=by
  unfold green decay;positivity
theorem flux_deriv (r:ℝ):HasDerivAt flux (mass r) r:=by
  unfold flux mass
  convert (decay_deriv r).neg.mul (((hasDerivAt_sinh r).const_mul 2).add (hasDerivAt_cosh r)) using 1 <;>simp only [Pi.add_apply,Pi.neg_apply,id_eq] <;>ring

theorem green_deriv {r:ℝ}(p:0<r):HasDerivAt green (flux r/area r) r:=by
  have H:(4*π*sinh r)≠0:=by positivity
  unfold green flux area
  convert (decay_deriv r).div ((hasDerivAt_sinh r).const_mul (4*π)) H using 1
  field_simp [pi_ne_zero,(sinh_pos_iff.mpr p).ne'] <;>ring

theorem radial_equation {r:ℝ}(p:0<r):
    deriv (fun x↦area x*deriv green x) r=3*area r*green r:=by
  have E:(fun x↦area x*deriv green x)=ᶠ[𝓝 r] flux:=by
    filter_upwards [lt_mem_nhds p] with x hx
    rw [(green_deriv hx).deriv]
    have H:area x≠0:=by unfold area;positivity
    field_simp
  rw [E.deriv_eq,(flux_deriv r).deriv];unfold area mass green
  field_simp [pi_ne_zero,(sinh_pos_iff.mpr p).ne'] <;>ring

theorem origin:Tendsto (fun r↦ -(area r*deriv green r)) (𝓝[>] 0) (𝓝 1):=by
  have T:Tendsto (fun r↦ -flux r) (𝓝[>] 0) (𝓝 (-flux 0)):=
    ((flux_deriv 0).continuousAt.neg.tendsto).mono_left nhdsWithin_le_nhds
  rw [show -flux 0=1 by norm_num [flux,decay]] at T
  apply T.congr';filter_upwards [self_mem_nhdsWithin] with r (p:0<r)
  rw [(green_deriv p).deriv];have H:area r≠0:=by unfold area;positivity
  field_simp

/-- The full angular integral of the weak radial equation, including
the unit Dirac mass at the origin. The derivative-weighted integrand is
extended across ρ=0 by its regular flux/mass, not the totalized value G(0). -/
theorem unit_source {R:ℝ}(f f':ℝ→ℝ)(D:∀r,HasDerivAt f (f' r) r)
    (C:Continuous f')(vanish:f R=0):
    (∫r in (0:ℝ)..R,flux r*f' r+mass r*f r)=f 0:=by
  have d (r:ℝ):HasDerivAt (fun x↦flux x*f x) (flux r*f' r+mass r*f r) r:=by
    convert (flux_deriv r).mul (D r) using 1 <;>ring
  have Fc:Continuous f:=continuous_iff_continuousAt.mpr fun r↦(D r).continuousAt
  have Ac:Continuous flux:=continuous_iff_continuousAt.mpr fun r↦(flux_deriv r).continuousAt
  have Mc:Continuous mass:=by unfold mass decay;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _↦d r)
    (((Ac.mul C).add (Mc.mul Fc)).intervalIntegrable ..),vanish];norm_num [flux,decay]

theorem decays:Tendsto green atTop (𝓝 0):=by
  have T:Tendsto decay atTop (𝓝 0):=tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0))
  apply squeeze_zero' (Filter.eventually_atTop.mpr ⟨1,fun r p↦(green_pos (by linarith)).le⟩) _ (by simpa using T.div_const (4*π*sinh 1))
  filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with r p
  unfold green
  exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    (mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr p) (by positivity))

#print axioms radial_equation
#print axioms unit_source
#print axioms decays
end AdS5CFT4.SUSY.ShockH3
