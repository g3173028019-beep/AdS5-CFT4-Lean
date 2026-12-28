import AdS5CFT4.Gauge.MassThermalBFLog
import AdS5CFT4.Gauge.MassThermalFermionViscosity
/-! Bosonic N=2* mass deformation at the BF bound. PW physical
α UV log coefficient m_b²/6 in z=L²/r. Since x=(πT z)^4,
α/[x^(1/2)(−log x)]→−m_b²/(24π²T²). Actual BF profile
supplies the factor π relating this source to horizon amplitude.
Canonical x_field=2√6 α. The same leading horizon focusing input
applies to both independent canonical fields.
-/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter
open scoped Topology
def alphaLogSource(m T:ℝ):ℝ:= -m^2/(24*π^2*T^2)
def canonicalBosonH(m T:ℝ):ℝ:=2*sqrt 6*π*alphaLogSource m T
def canonicalBoson(m T x:ℝ):ℝ:=canonicalBosonH m T*profile (1/2) x
theorem actual_PW_BF_mass {L:ℝ}(hL:0<L):
    HasDerivAt (fun y=>AdS5CFT4.Localization.PilchWarnerPotential.Vx L y 0)
      (16*(1/2:ℝ)*(1/2-1)/L^2) 0:=by
  convert AdS5CFT4.Localization.PilchWarnerPotential.massX hL using 1
  ring
theorem canonical_boson_source(m T:ℝ):
    Tendsto (fun x=>canonicalBoson m T x/(x^(1/2:ℝ)*(-log x))) (𝓝[>] (0:ℝ))
      (𝓝 (2*sqrt 6*alphaLogSource m T)):=by
  have h:=actual_BF_normalized_log.const_mul (canonicalBosonH m T)
  have J:canonicalBosonH m T*(1/π)=2*sqrt 6*alphaLogSource m T:=by
    unfold canonicalBosonH
    field_simp [pi_pos.ne']
  rw [J] at h
  convert h using 1
  funext x;unfold canonicalBoson;ring
theorem canonical_boson_horizon(m T:ℝ):
    canonicalBoson m T 1=canonicalBosonH m T:=by
  rw [canonicalBoson,exact_regular_horizon (by norm_num) (by norm_num),mul_one]
theorem canonical_H_boson_jet {m T:ℝ}(hT:0<T):
    HasDerivAt (canonicalBosonH m) (-2*canonicalBosonH m T/T) T:=by
  unfold canonicalBosonH alphaLogSource
  have j:=((hasDerivAt_pow 2 T).const_mul (24*π^2))
  have J:=((hasDerivAt_const T (-m^2)).div j (by positivity)).const_mul (2*sqrt 6*π)
  apply J.congr_deriv
  field_simp [hT.ne',pi_pos.ne'];ring

def leadingBosonBulkRatio(C m T:ℝ):ℝ:=
    (entropy0 C T*deriv (canonicalBosonH m) T/deriv (entropy0 C) T)^2
theorem exact_boson_bulk_ratio {C T:ℝ}(hC:0<C)(hT:0<T)(m:ℝ):
    leadingBosonBulkRatio C m T=1/(54*π^2)*(m/T)^4:=by
  unfold leadingBosonBulkRatio
  rw [actual_entropy_rewrite hC hT,(canonical_H_boson_jet hT).deriv]
  unfold canonicalBosonH alphaLogSource
  field_simp [hT.ne',pi_pos.ne']
  rw [sq_sqrt (by norm_num:0≤(6:ℝ))]
  ring
def leadingBulkRatio(C mb mf T:ℝ):ℝ:=leadingBosonBulkRatio C mb T+leadingFermionBulkRatio C mf T
theorem exact_highT_bulk_ratio {C T:ℝ}(hC:0<C)(hT:0<T)(mb mf:ℝ):
    leadingBulkRatio C mb mf T=
      1/(54*π^2)*(mb/T)^4+2*Gamma (3/4)^4/(9*π^3)*(mf/T)^2:=by
  rw [leadingBulkRatio,exact_boson_bulk_ratio hC hT,exact_fermion_bulk_ratio hC hT]
theorem EO_coefficients_in_original_conventions (mb mf T:ℝ):
    1/(54*π^2)*(mb/T)^4+2*Gamma (3/4)^4/(9*π^3)*(mf/T)^2=
      8*(1/(432*π^2)*(mb/T)^4)+(2/3)*(Gamma (3/4)^4/(3*π^3)*(mf/T)^2):=by ring
#print axioms actual_PW_BF_mass
#print axioms canonical_boson_source
#print axioms exact_highT_bulk_ratio
end AdS5CFT4.Gauge.MassThermal
