import AdS5CFT4.SUSY.ThermalLehmannMoment
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Holomorphic continuation of the *actual* thermal
Lehmann correlator into the open KMS strip. The moment
bound controls termwise complex derivatives on smaller
strips and proves every complex derivative moment;
no finite level cutoff or prior assumption of holomorphy. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set
open scoped Topology

def moment(d:Data)(k:ℕ)(z:ℂ):ℂ:=∑'p,momentCell d k p z

lemma moment_zero(d:Data)(z:ℂ):moment d 0 z=correlator d z:=by simp [moment,momentCell,correlator]

lemma innerStrip_open(d:Data)(η:ℝ):IsOpen (innerStrip d η):=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

lemma innerStrip_convex(d:Data)(η:ℝ):Convex ℝ (innerStrip d η):=by
  change Convex ℝ (Complex.imLm ⁻¹' Ioo (-d.beta+η) (-η))
  exact (convex_Ioo _ _).linear_preimage Complex.imLm

lemma thermal_moment_cell_deriv(d:Data)(k:ℕ)(p:Pair)(z:ℂ):
    HasDerivAt (momentCell d k p) (momentCell d (k+1) p z) z:=by
  have D:HasDerivAt (phase d p) (frequency d p) z:=by
    convert ((hasDerivAt_id z).const_mul (-Complex.I)).mul_const (gap d p:ℂ) using 1 <;>
      simp [frequency]
    funext y
    simp [phase]

  have E:=D.cexp.const_mul ((frequency d p)^k*(weight d p:ℂ))
  convert E using 1
  · funext x
    unfold momentCell cell
    ring
  · unfold momentCell cell
    rw [pow_succ]
    ring

theorem actual_thermal_derivative(d:Data)(k:ℕ)(z:ℂ){η:ℝ}(H:0<η)(Z:z∈innerStrip d η):
    HasDerivAt (moment d k) (moment d (k+1) z) z:=by
  exact hasDerivAt_tsum_of_isPreconnected (t:=innerStrip d η) (y₀:=z)
    (g:=momentCell d k) (g':=momentCell d (k+1))
    ((major_summable d).mul_right (RadialSpectralInverse.momentBound (k+1) η))
    (innerStrip_open d η) (innerStrip_convex d η).isPreconnected
    (fun p z _=>thermal_moment_cell_deriv d k p z)
    (fun p z Z=>actual_thermal_moment_bound d (k+1) p H Z)
    Z (actual_thermal_moment_absolute d k H Z).of_norm Z

def openStrip(d:Data):Set ℂ:={z|-d.beta<z.im∧z.im<0}

lemma openStrip_inner(d:Data)(z:ℂ)(Z:z∈openStrip d):∃η:ℝ,0<η∧z∈innerStrip d η:=by
  rcases Z with ⟨L,U⟩
  let η:ℝ:=min (d.beta+z.im) (-z.im)/2
  have PP:0<min (d.beta+z.im) (-z.im):=lt_min (by linarith) (by linarith)
  have P:0<η:=by dsimp [η];linarith
  refine ⟨η,P,?_⟩
  constructor
  · have T:=min_le_left (d.beta+z.im) (-z.im)
    dsimp [η] at *
    linarith
  · have T:=min_le_right (d.beta+z.im) (-z.im)
    dsimp [η] at *
    linarith

theorem actual_thermal_holomorphic(d:Data):DifferentiableOn ℂ (correlator d) (openStrip d):=by
  intro z Z
  obtain ⟨η,H,W⟩:=openStrip_inner d z Z
  have P:=actual_thermal_derivative d 0 z H W
  rw [show moment d 0=correlator d by funext w;exact moment_zero d w] at P
  exact P.differentiableAt.differentiableWithinAt

#print axioms actual_thermal_derivative
#print axioms actual_thermal_holomorphic
end AdS5CFT4.SUSY.ThermalLehmann
