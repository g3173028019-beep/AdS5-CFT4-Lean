import AdS5CFT4.Gauge.MassThermalRegular
import AdS5CFT4.Localization.PilchWarnerPotential
/-! High-T fermionic N=2* mass perturbation, leading ζ/η.
Use the original PW action and true physical canonical field
y=2√2 χ. Published UV source convention χ~m_f z/2 in FG z=L²/r,
with H=π L² T at leading order. This fixes the independent
actual regular solution amplitude. Eling–Oz focusing formula
ζ/η=(s dφ_H/ds)^2, at fixed source mass and conformal s∝T³, is
the explicit physical input; not an exact finite-mass background
or a full sound-channel fluctuation computation. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter
open scoped Topology

def chiSource(m T:ℝ):ℝ:=m/(2*π*T)
def canonicalFermionH(m T:ℝ):ℝ:=2*sqrt 2*(chiSource m T)*fermionHorizonPerSource
def canonicalFermion(m T x:ℝ):ℝ:=canonicalFermionH m T*profile (1/4) x
theorem actual_PW_linear_mass {L:ℝ}(hL:0<L):
    HasDerivAt (AdS5CFT4.Localization.PilchWarnerPotential.Vy L 0)
      (16*(1/4:ℝ)*(1/4-1)/L^2) 0:=by
  convert AdS5CFT4.Localization.PilchWarnerPotential.massY hL using 1
  ring
theorem canonical_fermion_source(m T:ℝ):
    Tendsto (fun x=>canonicalFermion m T x/x^(1/4:ℝ)) (𝓝[>] (0:ℝ))
      (𝓝 (2*sqrt 2*chiSource m T)):=by
  have h:=physical_delta3_horizon_source.const_mul (2*sqrt 2*chiSource m T)
  rw [mul_one] at h
  convert h using 1
  funext x;unfold canonicalFermion canonicalFermionH;ring
theorem canonical_fermion_horizon(m T:ℝ):
    canonicalFermion m T 1=canonicalFermionH m T:=by
  rw [canonicalFermion,exact_regular_horizon (by norm_num) (by norm_num),mul_one]
theorem canonical_H_fermion_jet {m T:ℝ}(hT:0<T):
    HasDerivAt (canonicalFermionH m) (-canonicalFermionH m T/T) T:=by
  unfold canonicalFermionH chiSource
  have j:=((hasDerivAt_id' T).const_mul (2*π))
  have J:=(((hasDerivAt_const T m).div j (by positivity)).const_mul (2*sqrt 2)).mul_const fermionHorizonPerSource
  apply J.congr_deriv
  field_simp [hT.ne',pi_pos.ne'];ring
def entropy0(C T:ℝ):ℝ:=C*T^3
theorem entropy_jet(C T:ℝ):HasDerivAt (entropy0 C) (3*C*T^2) T:=by
  unfold entropy0
  convert ((hasDerivAt_pow 3 T).const_mul C) using 1 <;>norm_num <;>ring
/-- The horizon focusing expression written with actual temperature
derivatives along the fixed source, in the conformal leading entropy
background. For all scalar profiles φ(T) it has the factor T/3. -/
theorem actual_entropy_rewrite {C T:ℝ}(hC:0<C)(hT:0<T)(q:ℝ):
    entropy0 C T*q/deriv (entropy0 C) T=T*q/3:=by
  rw [(entropy_jet C T).deriv];unfold entropy0;field_simp [hC.ne',hT.ne']

def leadingFermionBulkRatio(C m T:ℝ):ℝ:=
    (entropy0 C T*deriv (canonicalFermionH m) T/deriv (entropy0 C) T)^2
theorem exact_fermion_bulk_ratio {C T:ℝ}(hC:0<C)(hT:0<T)(m:ℝ):
    leadingFermionBulkRatio C m T=2*Gamma (3/4)^4/(9*π^3)*(m/T)^2:=by
  unfold leadingFermionBulkRatio
  rw [actual_entropy_rewrite hC hT,(canonical_H_fermion_jet hT).deriv]
  unfold canonicalFermionH chiSource fermionHorizonPerSource
  rw [div_pow]
  -- use positive denominator and the exact squared canonical rescaling
  field_simp [hT.ne',pi_pos.ne',(sqrt_pos.2 pi_pos).ne']
  rw [sq_sqrt pi_pos.le,sq_sqrt (by norm_num:0≤(2:ℝ))]
  ring
#print axioms actual_PW_linear_mass
#print axioms canonical_fermion_source
#print axioms canonical_H_fermion_jet
#print axioms exact_fermion_bulk_ratio
end AdS5CFT4.Gauge.MassThermal
