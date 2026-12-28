import AdS5CFT4.Gauge.FreeCurrentVacuum
import AdS5CFT4.Gauge.FreeThermalPair
import AdS5CFT4.Protected.RCurrentNormalization
import AdS5CFT4.Moduli.RenyiRebuiltFreeModes
/-! Exact free positive-frequency R-current pair spectrum (no diagonal
transport peak). The thermal Kubo spectral prescription is the Gibbs
commutator of the quadratic scalar/Weyl currents with particle-antiparticle
opposite momenta, as in the already established free pair Lehmann
factors. It acts on the two independently measured Wick coefficients.
No weak collision-rate model is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.FreeCurrent
open Real MeasureTheory Set
open AdS5CFT4.Protected.Witten.RCurrent (charge generator_index freeCJ)
open FreeThermal
open AdS5CFT4.Moduli.RenyiRebuilt (bose1 fermi1 bose1_integral fermi1_integral bose1_L1 fermi1_L1)
open scoped BigOperators

def scalarNorm:ℝ:=1/(4*π^4)
def fermionNorm:ℝ:=(∑i:Fin 4,(charge i)^2)/(2*π^4)
theorem actual_CJ(n:ℕ):(n:ℝ)*(scalarNorm+fermionNorm)=freeCJ n:=by
  unfold scalarNorm fermionNorm freeCJ
  rw [generator_index];ring
def pairB(z:ℝ):ℝ:=∑' n:ℕ,probB z n*(∑'m:ℕ,probB z m*bosonComm n m)
def pairF(z:ℝ):ℝ:=∑n:Fin 2,probF z n*(∑m:Fin 2,probF z m*fermionComm n m)
def pairSpectral(n:ℕ)(T Ω:ℝ):ℝ:=(n:ℝ)*
  (FreeCurrent.vacuumSpectral scalarNorm Ω*pairB (gibbs T (Ω/2))+
   FreeCurrent.vacuumSpectral fermionNorm Ω*pairF (gibbs T (Ω/2)))
def pairConductivity(n:ℕ)(T Ω:ℝ):ℝ:=pairSpectral n T Ω/Ω
def vacuumConductivity(n:ℕ)(Ω:ℝ):ℝ:=FreeCurrent.vacuumSpectral (freeCJ n) Ω/Ω
theorem vacuum_sigma(n:ℕ){Ω:ℝ}(hΩ:0<Ω):vacuumConductivity n Ω=(n:ℝ)*Ω/(16*π):=by
  unfold vacuumConductivity FreeCurrent.vacuumSpectral freeCJ
  field_simp [hΩ.ne',pi_ne_zero] <;>ring
theorem true_pair_sigma(n:ℕ){T Ω:ℝ}(hT:0<T)(hΩ:0<Ω):
    pairConductivity n T Ω=(n:ℝ)*Ω/(16*π)*
      ((1/3:ℝ)*(1+2/(exp (Ω/(2*T))-1))+
       (2/3:ℝ)*(1-2/(exp (Ω/(2*T))+1))):=by
  obtain ⟨B,F⟩:=thermal_pair_factors hT hΩ
  unfold pairConductivity pairSpectral FreeCurrent.vacuumSpectral scalarNorm fermionNorm pairB pairF
  rw [generator_index,B,F]
  have b:exp (Ω/(2*T))-1≠0:=(sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))).ne'
  field_simp [hΩ.ne',pi_ne_zero,b,show exp (Ω/(2*T))+1≠0 by positivity]
  ring
def continuumExcess(n:ℕ)(T Ω:ℝ):ℝ:=pairConductivity n T Ω-vacuumConductivity n Ω
theorem actual_excess(n:ℕ){T Ω:ℝ}(hT:0<T)(hΩ:0<Ω):
    continuumExcess n T Ω=(n:ℝ)/(24*π)*
       (bose1 (1/(2*T)) Ω-2*fermi1 (1/(2*T)) Ω):=by
  rw [continuumExcess,true_pair_sigma n hT hΩ,vacuum_sigma n hΩ]
  unfold bose1 fermi1
  rw [show 1/(2*T)*Ω=Ω/(2*T) by ring]
  have b:exp (Ω/(2*T))-1≠0:=(sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))).ne'
  field_simp [pi_ne_zero,b,show exp (Ω/(2*T))+1≠0 by positivity] <;>ring
/-- The positive-frequency continuum alone has zero integral excess.
The diagonal ballistic measure is deliberately excluded. This is NOT
the strong-coupling current sum rule. -/
theorem genuine_continuum_zero(n:ℕ){T:ℝ}(hT:0<T):
    IntegrableOn (continuumExcess n T) (Ioi 0) ∧
    (∫Ω in Ioi (0:ℝ),continuumExcess n T Ω)=0:=by
  have hk:0<1/(2*T):=by positivity
  have J:=((bose1_L1 hk).sub ((fermi1_L1 hk).const_mul 2)).const_mul ((n:ℝ)/(24*π))
  constructor
  · apply J.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with Ω hΩ
    exact (actual_excess n hT hΩ).symm
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun Ω hΩ=>actual_excess n hT hΩ),
       integral_const_mul,integral_sub (bose1_L1 hk) ((fermi1_L1 hk).const_mul _),
       integral_const_mul,bose1_integral hk,fermi1_integral hk]
    ring
#print axioms actual_CJ
#print axioms true_pair_sigma
#print axioms genuine_continuum_zero
end AdS5CFT4.Gauge.FreeCurrent
