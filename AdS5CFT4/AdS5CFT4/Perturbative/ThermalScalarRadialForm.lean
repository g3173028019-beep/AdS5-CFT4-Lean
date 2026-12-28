import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! # Actual AdS5 radial thermal-scalar quadratic form, not a Gaussian ansatz

Physical input: leading thermal scalar effective equation (Harmark,
arXiv:2402.06001 Eq.(4.14)) for IIB on the global AdS5×S5 metric with
constant dilaton, unit AdS radius, s-wave on S³ and S⁵, no B-flux.
sqrt(g_E)=r³ times angular volumes, and g^{rr}=1+r². Thus
[-r^{-3}∂_r(r³(1+r²)∂_r)+k²r²]χ=(2/l_s²-k²)χ,
k=β/(2π l_s²), with flat IIB mass intercept -2/l_s² an explicit input.

On a genuine smooth radial form core, derive the exact four-dimensional
harmonic lower bound by completing the square and actual improper
integration by parts. No assertion that the full curved ground state
is a Gaussian, nor full quantum corrected thermal scalar EOM.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalScalar
open Real Set MeasureTheory Filter
open scoped Topology

def massDensity (f : ℝ→ℝ) (r : ℝ) := r^3*(f r)^2
def derivDensity (d : ℝ→ℝ) (r : ℝ) := r^3*(d r)^2
def momentDensity (f : ℝ→ℝ) (r : ℝ) := r^5*(f r)^2
def crossDensity (f d : ℝ→ℝ) (r : ℝ) := r^4*f r*d r

structure RadialCore where
  val : ℝ→ℝ
  d : ℝ→ℝ
  fder : ∀ r,HasDerivAt val (d r) r
  dcont : Continuous d
  massI : IntegrableOn (massDensity val) (Ioi 0)
  kineticI : IntegrableOn (derivDensity d) (Ioi 0)
  potentialI : IntegrableOn (momentDensity val) (Ioi 0)
  curvedI : IntegrableOn (momentDensity d) (Ioi 0)
  massP : 0<∫ r in Ioi (0:ℝ),massDensity val r
  decay : Tendsto (fun r:ℝ=>r^4*(val r)^2) atTop (𝓝 0)

def mass (f : RadialCore) := ∫ r in Ioi (0:ℝ),massDensity f.val r
def kinetic (f : RadialCore) := ∫ r in Ioi (0:ℝ),derivDensity f.d r
def potential (f : RadialCore) := ∫ r in Ioi (0:ℝ),momentDensity f.val r
def curved (f : RadialCore) := ∫ r in Ioi (0:ℝ),momentDensity f.d r

theorem val_continuous (f : RadialCore) : Continuous f.val :=
  continuous_iff_continuousAt.mpr (fun r=>(f.fder r).continuousAt)

theorem crossI (f : RadialCore) : IntegrableOn (crossDensity f.val f.d) (Ioi 0) := by
  have H : IntegrableOn (fun r:ℝ=>(derivDensity f.d r+momentDensity f.val r)/2) (Ioi 0) :=
    (f.kineticI.add f.potentialI).div_const _
  apply H.mono' ((show Continuous (crossDensity f.val f.d) by
    unfold crossDensity
    exact (continuous_id.pow 4 |>.mul (val_continuous f)).mul f.dcont).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
  have h0 : 0<r := hr
  rw [Real.norm_eq_abs,abs_le]
  have E : 0≤r^3 := by positivity
  unfold crossDensity derivDensity momentDensity
  constructor
  · nlinarith only [mul_nonneg E (sq_nonneg (f.d r+r*f.val r))]
  · nlinarith only [mul_nonneg E (sq_nonneg (f.d r-r*f.val r))]

theorem radial_cross (f : RadialCore) :
    (∫ r in Ioi (0:ℝ),crossDensity f.val f.d r)= -2*mass f := by
  have D (r : ℝ) : HasDerivAt (fun r:ℝ=>r^4*(f.val r)^2)
      (4*massDensity f.val r+2*crossDensity f.val f.d r) r := by
    convert (((hasDerivAt_id r).pow 4).mul ((f.fder r).pow 2)) using 1
    · rfl
    · simp only [Pi.pow_apply,Pi.mul_apply,id,one_mul,massDensity,crossDensity]
      ring
  have I : IntegrableOn (fun r=>4*massDensity f.val r+2*crossDensity f.val f.d r) (Ioi 0) :=
    (f.massI.const_mul _).add ((crossI f).const_mul _)
  have B := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun r _=>D r) I f.decay
  rw [integral_add (f.massI.const_mul _) ((crossI f).const_mul _),
    integral_const_mul,integral_const_mul] at B
  simp only [zero_pow (by norm_num : (4:ℕ)≠0),zero_mul,sub_zero] at B
  unfold mass
  linarith

theorem flat_lower (f : RadialCore) (k : ℝ) :
    4*k*mass f≤kinetic f+k^2*potential f := by
  let g (r : ℝ) := derivDensity f.d r+k^2*momentDensity f.val r+2*k*crossDensity f.val f.d r
  have I : IntegrableOn g (Ioi 0) :=
    (f.kineticI.add (f.potentialI.const_mul _)).add ((crossI f).const_mul _)
  have N : 0≤∫ r in Ioi (0:ℝ),g r := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
    have E : g r=r^3*(f.d r+k*r*f.val r)^2 := by unfold g derivDensity momentDensity crossDensity;ring
    rw [E]
    change 0<r at hr
    positivity
  change 0≤∫ r in Ioi (0:ℝ),derivDensity f.d r+k^2*momentDensity f.val r+2*k*crossDensity f.val f.d r at N
  have M : IntegrableOn (fun r=>k^2*momentDensity f.val r) (Ioi 0) := f.potentialI.const_mul _
  have K : IntegrableOn (fun r=>derivDensity f.d r+k^2*momentDensity f.val r) (Ioi 0) :=
    f.kineticI.add M
  have C : IntegrableOn (fun r=>2*k*crossDensity f.val f.d r) (Ioi 0) := (crossI f).const_mul _
  rw [integral_add K C,integral_add f.kineticI M,integral_const_mul,integral_const_mul,radial_cross] at N
  change 0≤kinetic f+k^2*potential f+2*k*(-2*mass f) at N
  linarith

theorem kinetic_nn (f : RadialCore) : 0≤kinetic f := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
  change 0<r at hr
  unfold derivDensity
  positivity
theorem potential_nn (f : RadialCore) : 0≤potential f := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
  change 0<r at hr
  unfold momentDensity
  positivity
theorem curved_nn (f : RadialCore) : 0≤curved f := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
  change 0<r at hr
  unfold momentDensity
  positivity

def rayleigh (k : ℝ) (f : RadialCore) :=
  (kinetic f+curved f+k^2*potential f)/mass f

theorem actual_curved_lower (k : ℝ) (f : RadialCore) : 4*k≤rayleigh k f := by
  unfold rayleigh
  apply (le_div_iff₀ (show 0<mass f from f.massP)).mpr
  linarith only [flat_lower f k,curved_nn f]

#print axioms radial_cross
#print axioms flat_lower
#print axioms actual_curved_lower
end AdS5CFT4.Perturbative.ThermalScalar
