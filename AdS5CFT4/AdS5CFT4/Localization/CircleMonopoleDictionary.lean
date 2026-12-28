import AdS5CFT4.Localization.CircleImageFourierMode
import AdS5CFT4.Localization.CircleMTheoryRadius
import AdS5CFT4.Moduli.SU2MonopoleReducedFlux
/-! # Selected single monopole instanton / M-circle Fourier mode
In three Euclidean dimensions the already-verified static
Prasad–Sommerfield SU(2) fields are a finite-action monopole
instanton on the Coulomb branch (one active scalar). Reuse the
actual reduced magnetic and covariant derivative tensor jets, their
original color-trace density, spherical Jacobian and actual
radial integral with the 3d coupling, not a fitted instanton action.
With Higgs eigenvalue gap v, the D2 separation is 2πα'v and the
ordinary M-circle radius is α'e3². Thus the measured unit
monopole action 4πv/gYM3² coincides with the actual first Fourier
mode attenuation r/R11. The asymptotic magnetic flux projects to
individual charge-one diagonal fluxes ∓2π in a gauge aligned with
the Higgs direction; this gives the relative dual photon phase.
The full Cartesian non-Abelian composed-field derivative identification
was not kernel-closed in the existing Moduli lane; here it is the
verified radial jet ansatz, not a claim of that missing PDE.
This tests the real suppression and phase, not a derivation of
the quantum fluctuation prefactor, higher-charge measure,
non-Abelian IR limit, or full M-dimensional geometry.
-/
noncomputable section
open Real Complex MeasureTheory Filter Set Matrix
open scoped Topology Interval
namespace AdS5CFT4.Localization.CircleMonopoleDictionary
open Moduli.SU2Monopole CircleMTheoryRadius CircleReduction CircleImageFourierMode

open Moduli.D3BornInfeld (Vec)

def reducedB(v r:ℝ)(n:Vec):Fin 3→Vec:=
  bJet n (gaugeProfile (PSK v) r)
    (gaugeSlope (PSK v r) (-PSK v r*PSH v r) r) r
def reducedD(v r:ℝ)(n:Vec):Fin 3→Vec:=
  covJet n (gaugeProfile (PSK v) r) (PSH v r) ((1-PSK v r^2)/r^2) r
def reducedDensity(v g2 r:ℝ)(n:Vec):ℝ:=
  ((∑ i:Fin 3,(Matrix.trace (colour (reducedB v r n i)*colour (reducedB v r n i))).re)+
    (∑ i:Fin 3,(Matrix.trace (colour (reducedD v r n i)*colour (reducedD v r n i))).re))/g2
theorem measured_reduced_density{v r:ℝ}(V:0<v)(R:0<r)(g2:ℝ)(n:Vec)
    (N:Moduli.D3BornInfeld.sq n=1):reducedDensity v g2 r n=radialDensity v r/g2:=by
  have B:reducedB v r n=fun i a↦ -reducedD v r n i a:=by
    funext i a;exact reduced_PS_bogomolny V R n N i a
  have D:reducedD v r n=radialTensor n ((1-PSK v r^2)/r^2) (PSH v r*PSK v r/r):=by
    funext i a
    unfold reducedD
    rw [raw_covariant,N]
    unfold gaugeProfile radialTensor
    field_simp [R.ne'];ring
  unfold reducedDensity
  rw [trace_frob,trace_frob,B]
  have E:frob (fun i a↦ -reducedD v r n i a)=frob (reducedD v r n):=by unfold frob;simp
  rw [E,D,radial_frob N]
  unfold radialDensity
  ring

def euclideanAction(v g2:ℝ):ℝ:=
  ∫r in Ioi (0:ℝ),∫φ in (0:ℝ)..2*Real.pi,∫θ in (0:ℝ)..Real.pi,
    (sphericalTangent r θ φ).det*
      reducedDensity v g2 r (normal (sphericalPoint r θ φ))
theorem actual_mono_action{v:ℝ}(V:0<v)(g2:ℝ):euclideanAction v g2=4*Real.pi*v/g2:=by
  rw [←true_magnetic_mass V g2]
  unfold euclideanAction mass
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r R
  have E(θ φ:ℝ):reducedDensity v g2 r (normal (sphericalPoint r θ φ))=radialDensity v r/g2:=
    measured_reduced_density V R g2 _ (normalized (spherical_nonzero R θ φ))
  simp_rw [E,spherical_jacobian]
  change Moduli.D3BIon.measuredFlux r (radialDensity v r/g2)=_
  rw [Moduli.D3BIon.measuredFlux_actual];ring

theorem true_unit_action{gs α R v:ℝ}(G:0<gs)(A:0<α)(R0:0<R)(V:0<v):
    euclideanAction v (gYM2 (e3 gs R))=
      attenuation (2*Real.pi*α*v) (2*Real.pi*MRadius gs α R) 1:=by
  rw [actual_mono_action V,m_radius A.le,actual_e3 R0.ne']
  unfold gYM2 attenuation
  norm_num
  field_simp [G.ne',A.ne',R0.ne',Real.pi_ne_zero]
  <;>ring

/-- In the Cartan frame selected by the asymptotic scalar, actual
T₃=σ₃/2; the already-measured projected flux is -4π. -/
def cartanFlux(v r:ℝ):Matrix (Fin 2) (Fin 2) ℂ:=
  (reducedFlux v r:ℂ) • colour (basis 2)
theorem diagonal_entries(v r:ℝ):
    (cartanFlux v r 0 0).re=reducedFlux v r/2 ∧
    (cartanFlux v r 1 1).re= -reducedFlux v r/2:=by
  constructor <;> norm_num [cartanFlux,colour,basis,δ,AdS5CFT4.SUSY.pauli,
    Matrix.smul_apply,Complex.mul_re,Complex.mul_im]
  <;>ring
theorem limiting_charge_pair{v:ℝ}(V:0<v):
    Tendsto (fun r↦(cartanFlux v r 0 0).re) atTop (𝓝 (-2*Real.pi)) ∧
    Tendsto (fun r↦(cartanFlux v r 1 1).re) atTop (𝓝 (2*Real.pi)):=by
  simp_rw [(diagonal_entries v _).1,(diagonal_entries v _).2]
  constructor
  · convert (reduced_flux_infty V).div_const 2 using 1 <;>ring
  · convert ((reduced_flux_infty V).neg).div_const 2 using 1 <;>ring

def monoPhase(σ0 σ1:ℝ):ℂ:=CircleWilsonHolonomy.phase
  (σ0*(-2*Real.pi)/(2*Real.pi)+σ1*(2*Real.pi)/(2*Real.pi))
def relativePosition(gs α R σ0 σ1:ℝ):ℝ:=physical8 gs α R σ1-physical8 gs α R σ0
theorem phase_dictionary{gs α R:ℝ}(G:0<gs)(A:0<α)(R0:0<R)(σ0 σ1:ℝ):
    monoPhase σ0 σ1=CircleWilsonHolonomy.phase (relativePosition gs α R σ0 σ1/MRadius gs α R):=by
  unfold monoPhase relativePosition physical8
  rw [actual_e3 R0.ne',m_radius A.le]
  congr 1
  field_simp [Real.pi_ne_zero,G.ne',A.ne',R0.ne']
  <;>ring

def firstModeWeight(gs α R v σ0 σ1:ℝ):ℂ:=
  (Real.exp (-attenuation (2*Real.pi*α*v) (2*Real.pi*MRadius gs α R) 1):ℂ)*
    CircleWilsonHolonomy.phase (relativePosition gs α R σ0 σ1/MRadius gs α R)
theorem unit_weight_dictionary{gs α R v:ℝ}(G:0<gs)(A:0<α)(R0:0<R)(V:0<v)(σ0 σ1:ℝ):
    firstModeWeight gs α R v σ0 σ1=
      (Real.exp (-euclideanAction v (gYM2 (e3 gs R))):ℂ)*monoPhase σ0 σ1:=by
  unfold firstModeWeight
  rw [←true_unit_action G A R0 V,←phase_dictionary G A R0]
/-- Compare the actual k=1 Fourier coefficient times its mode
phase to the independently normalized monopole weight. The
remaining polynomial prefactor is measured on the gravity side,
not identified with an instanton fluctuation determinant. -/
theorem actual_first_mode_bridge{gs α R v:ℝ}(G:0<gs)(A:0<α)(R0:0<R)(V:0<v)(σ0 σ1:ℝ):
    physicalCoeff 3 (2*Real.pi*α*v) (2*Real.pi*MRadius gs α R) 1*
      CircleWilsonHolonomy.phase (relativePosition gs α R σ0 σ1/MRadius gs α R)=
      ((Real.pi/(8*(2*Real.pi*MRadius gs α R)*(2*Real.pi*α*v)^5)*
        (3+3*euclideanAction v (gYM2 (e3 gs R))+(euclideanAction v (gYM2 (e3 gs R)))^2):ℝ):ℂ)*
      ((Real.exp (-euclideanAction v (gYM2 (e3 gs R))):ℂ)*monoPhase σ0 σ1):=by
  have R1:0<2*Real.pi*α*v:=by positivity
  have L1:0<2*Real.pi*MRadius gs α R:=by unfold MRadius dualString;positivity
  rw [M2_fourier_coefficient R1 L1,←phase_dictionary G A R0]
  unfold coefficient3
  rw [←true_unit_action G A R0 V]
  push_cast;ring
#print axioms actual_mono_action
#print axioms true_unit_action
#print axioms limiting_charge_pair
#print axioms unit_weight_dictionary
#print axioms actual_first_mode_bridge
end AdS5CFT4.Localization.CircleMonopoleDictionary
