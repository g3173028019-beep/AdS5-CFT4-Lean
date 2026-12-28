import AdS5CFT4.Gauge.FreeThermalPair
import AdS5CFT4.Gauge.FreeThermalVacuumSpectral
import AdS5CFT4.Gauge.FreeWeylShear
import AdS5CFT4.Moduli.D3ThermalGas
/-! Finite-color free N=4 thermal positive-frequency pair continuum.
The vacuum species weights come from actual Gaussian stress contractions
and the independent spatial-zero Laplace transform. Thermal factors
come from exact opposite-momentum mode Gibbs commutators, not a fitted
finite-temperature shape. The statement concerns the continuum of pair
creation/annihilation (nonzero-frequency quadratic operator terms);
the number-conserving zero-frequency thermal response is not included. -/
noncomputable section
namespace AdS5CFT4.Gauge.FreeThermal
open Real Set Filter MeasureTheory Moduli.Black.Gas
open scoped BigOperators
def scalarCT:ℝ:=2*FreeScalar.scalarShear (1/(4*π^2)) 1
def vectorCT:ℝ:=2*FreeVector.vectorShear (1/(4*π^2)) 1
def weylCT:ℝ:=2*FreeWeyl.weylShear (1/(2*π^2)) 1
theorem component_CT:scalarCT=1/(3*π^4) ∧ vectorCT=4/π^4 ∧ weylCT=1/π^4:=by
  refine ⟨?_,?_,?_⟩
  · unfold scalarCT;simpa only [one_pow,mul_one] using FreeScalar.scalar_CT 1 (by norm_num)
  · unfold vectorCT;simpa only [one_pow,mul_one] using FreeVector.vector_CT 1 (by norm_num)
  · unfold weylCT;simpa only [one_pow,mul_one] using FreeWeyl.weyl_CT 1 (by norm_num)
def pairB (z:ℝ):ℝ:=∑'n:ℕ,probB z n*(∑'m:ℕ,probB z m*bosonComm n m)
def pairF (z:ℝ):ℝ:=∑n:Fin 2,probF z n*(∑m:Fin 2,probF z m*fermionComm n m)
def vacuumPairs (d Ω:ℝ):ℝ:=d*(6*vacuumSpectral scalarCT Ω+vacuumSpectral vectorCT Ω+4*vacuumSpectral weylCT Ω)
def thermalPairs (d T Ω:ℝ):ℝ:=
  let z:=gibbs T (Ω/2)
  d*((6*vacuumSpectral scalarCT Ω+vacuumSpectral vectorCT Ω)*pairB z+
      (4*vacuumSpectral weylCT Ω)*pairF z)
def continuumExcess (d T Ω:ℝ):ℝ:=thermalPairs d T Ω-vacuumPairs d Ω
theorem vacuum_pairs_total (d Ω:ℝ):vacuumPairs d Ω=d*Ω^4/(64*π):=by
  obtain ⟨s,v,w⟩:=component_CT
  unfold vacuumPairs vacuumSpectral;rw [s,v,w];field_simp [pi_ne_zero] <;>ring
theorem true_continuum {T Ω:ℝ} (h:0<T) (p:0<Ω) (d:ℝ):
    thermalPairs d T Ω=d*Ω^4/(64*π)*
      ((3/5:ℝ)*(1+2/(Real.exp (Ω/(2*T))-1))+(2/5:ℝ)*(1-2/(Real.exp (Ω/(2*T))+1))) :=by
  obtain ⟨s,v,w⟩:=component_CT
  obtain ⟨B,F⟩:=thermal_pair_factors h p
  unfold thermalPairs vacuumSpectral pairB pairF;dsimp only []
  rw [B,F,s,v,w]
  have b:Real.exp (Ω/(2*T))-1≠0:=(sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  have f:Real.exp (Ω/(2*T))+1≠0:=by positivity
  field_simp [pi_ne_zero,b,f] <;>ring
theorem relative_continuum {T Ω:ℝ} (h:0<T) (p:0<Ω) (d:ℝ):
    continuumExcess d T Ω/Ω=d/(32*π)*((3/5:ℝ)*bose (1/(2*T)) Ω-(2/5:ℝ)*fermi (1/(2*T)) Ω):=by
  unfold continuumExcess;rw [true_continuum h p,vacuum_pairs_total]
  unfold bose fermi
  rw [show 1/(2*T)*Ω=Ω/(2*T) by ring]
  have b:Real.exp (Ω/(2*T))-1≠0:=(sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  have f:Real.exp (Ω/(2*T))+1≠0:=by positivity
  field_simp [pi_ne_zero,p.ne',b,f] <;>ring
theorem continuum_integrable {T:ℝ} (h:0<T) (d:ℝ):
    IntegrableOn (fun Ω=>continuumExcess d T Ω/Ω) (Ioi 0):=by
  have p:0<1/(2*T):=by positivity
  have I:=(((bose_integrable p).const_mul (3/5:ℝ)).sub ((fermi_integrable p).const_mul (2/5:ℝ))).const_mul (d/(32*π))
  apply I.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Ω w
  exact (relative_continuum h w d).symm
theorem continuum_moment {T:ℝ} (h:0<T) (d:ℝ):
    (2/π)*(∫Ω in Ioi (0:ℝ),continuumExcess d T Ω/Ω)=freeEnergyDensity d T/30:=by
  have p:0<1/(2*T):=by positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (fun Ω w=>relative_continuum h w d)]
  rw [integral_const_mul,integral_sub ((bose_integrable p).const_mul _) ((fermi_integrable p).const_mul _),
    integral_const_mul,integral_const_mul,bose_integral p,fermi_integral p,free_density h]
  field_simp [h.ne',pi_ne_zero] <;>ring
#print axioms true_continuum
#print axioms continuum_moment
end AdS5CFT4.Gauge.FreeThermal

