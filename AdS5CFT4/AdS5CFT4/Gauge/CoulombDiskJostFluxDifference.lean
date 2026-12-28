import AdS5CFT4.Gauge.CoulombDiskJostUVRegular
import AdS5CFT4.Gauge.CoulombDiskBrokenEquation
/-! Actual difference of the complex radial canonical momenta of
each above-gap unit-source mode. Since the same Schrödinger solution
determines all fifteen transverse sectors, their original Maxwell
variables differ by sech factors. Their common UV divergent part
cancels before taking the limit. Inward flux sign, real difference.
No claim of analytic continuation through zero frequency. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskJost
open Complex Real Set Filter
open AdS5CFT4.Moduli.RGWall.Disk.CB (k kpos)
open AdS5CFT4.Gauge.CoulombDiskCurrent
open AdS5CFT4.Gauge.CoulombDiskBroken (actual_mixed_compact_weight actual_weight)
open scoped Topology
theorem actual_mode_ratios {L a z p:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(pp:0<p):
    normalizedMode L a (-1) p z=normalizedMode L a 2 p z/(Real.cosh (k L a*z):ℂ)∧
    normalizedMode L a (-4) p z=normalizedMode L a 2 p z/(Real.cosh (k L a*z):ℂ)^2:=by
  have C:0<Real.cosh (k L a*z):=Real.cosh_pos _
  have P:0<weightCompact L a 2 z:=by unfold weightCompact W;positivity [sub_pos.mpr (compactCoord_lt (kpos hl ha) hz)]
  have A:weightCompact L a (-1) z=weightCompact L a 2 z*Real.cosh (k L a*z)^2:=by
    rw [actual_mixed_compact_weight hl ha hz,(actual_compact_weights hl ha hz).1]
  have B:weightCompact L a (-4) z=weightCompact L a 2 z*Real.cosh (k L a*z)^4:=by
    rw [(actual_compact_weights hl ha hz).2,(actual_compact_weights hl ha hz).1]
  have S:((Real.sqrt (weightCompact L a 2 z):ℝ):ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.2 P).ne'
  have T:(Real.cosh (k L a*z):ℂ)≠0:=ofReal_ne_zero.mpr C.ne'
  have N:sourceAmp L a p≠0:=(actual_source_norm hl ha pp).2
  unfold normalizedMode
  rw [actual_source_factor hl ha hz (-1) p,actual_source_factor hl ha hz (-4) p,actual_source_factor hl ha hz 2 p,A,B,
    Real.sqrt_mul P.le,Real.sqrt_mul P.le,Real.sqrt_sq C.le,show Real.cosh (k L a*z)^4=(Real.cosh (k L a*z)^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _)]
  push_cast
  constructor <;>field_simp [S,T,N] <;>ring
theorem actual_derivative_ratios {L a z p:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(pp:0<p):
    deriv (normalizedMode L a (-1) p) z=
      deriv (normalizedMode L a 2 p) z/(Real.cosh (k L a*z):ℂ)-
        ((k L a:ℂ)*(Real.sinh (k L a*z):ℂ)/(Real.cosh (k L a*z):ℂ)^2)*normalizedMode L a 2 p z∧
    deriv (normalizedMode L a (-4) p) z=
      deriv (normalizedMode L a 2 p) z/(Real.cosh (k L a*z):ℂ)^2-
        (2*(k L a:ℂ)*(Real.sinh (k L a*z):ℂ)/(Real.cosh (k L a*z):ℂ)^3)*normalizedMode L a 2 p z:=by
  have D:=(normalized_actual_derivative hl ha hz (p:=p) 2).deriv
  have J:=normalized_actual_derivative hl ha hz (p:=p) 2
  have C:=((((hasDerivAt_id' z).const_mul (k L a)).cosh)).ofReal_comp
  have T:(Real.cosh (k L a*z):ℂ)≠0:=ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have A:normalizedMode L a (-1) p=ᶠ[𝓝 z] fun t=>normalizedMode L a 2 p t/(Real.cosh (k L a*t):ℂ):=
    (eventually_gt_nhds hz).mono fun t ht=>(actual_mode_ratios hl ha ht pp).1
  have B:normalizedMode L a (-4) p=ᶠ[𝓝 z] fun t=>normalizedMode L a 2 p t/(Real.cosh (k L a*t):ℂ)^2:=
    (eventually_gt_nhds hz).mono fun t ht=>(actual_mode_ratios hl ha ht pp).2
  constructor
  · rw [((J.div C T).congr_of_eventuallyEq A).deriv,D]
    simp only [Pi.pow_apply,Complex.ofReal_mul,Complex.ofReal_one,mul_one]
    field_simp [T] <;>ring
  · rw [((J.div (C.pow 2) (pow_ne_zero 2 T)).congr_of_eventuallyEq B).deriv,D]
    simp only [Pi.pow_apply,Complex.ofReal_mul,Complex.ofReal_one,mul_one]
    field_simp [T] <;>ring
def fluxDifference(L a q p z:ℝ):ℂ:=
    (W L a q z:ℂ)*deriv (normalizedMode L a q p) z-(W L a 2 z:ℂ)*deriv (normalizedMode L a 2 p) z
theorem actual_flux_difference_shapes {L a z p:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(pp:0<p):
    fluxDifference L a (-1) p z=(a/L:ℂ)*(
      ((Real.sinh (k L a*z):ℂ)/((Real.cosh (k L a*z):ℂ)*((Real.cosh (k L a*z):ℂ)+1)))*deriv (normalizedMode L a 2 p) z-
      (k L a:ℂ)/(Real.cosh (k L a*z):ℂ)*normalizedMode L a 2 p z)∧
    fluxDifference L a (-4) p z=(a/L:ℂ)*(
      (Real.sinh (k L a*z):ℂ)/(Real.cosh (k L a*z):ℂ)*deriv (normalizedMode L a 2 p) z-
      2*(k L a:ℂ)*normalizedMode L a 2 p z):=by
  have C:0<Real.cosh (k L a*z):=Real.cosh_pos _
  have S:0<Real.sinh (k L a*z):=Real.sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)
  have E:((Real.cosh (k L a*z):ℂ))^2-(Real.sinh (k L a*z):ℂ)^2=1:=by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (k L a*z)
  have J0:((Real.cosh (k L a*z):ℂ)-1)*((Real.cosh (k L a*z):ℂ)+1)=(Real.sinh (k L a*z):ℂ)^2:=by linear_combination E
  have pn:(Real.cosh (k L a*z):ℂ)+1≠0:=by exact_mod_cast (by positivity:Real.cosh (k L a*z)+1≠0)
  unfold fluxDifference
  rw [(actual_derivative_ratios hl ha hz pp).1,(actual_derivative_ratios hl ha hz pp).2,
    actual_weight hl ha hz,(explicit_weights hl ha hz).1,(explicit_weights hl ha hz).2]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one]
  generalize deriv (normalizedMode L a 2 p) z = U
  generalize normalizedMode L a 2 p z=V
  have cn:(Real.cosh (k L a*z):ℂ)≠0:=ofReal_ne_zero.mpr C.ne'
  have sn:(Real.sinh (k L a*z):ℂ)≠0:=ofReal_ne_zero.mpr S.ne'
  generalize (Real.cosh (k L a*z):ℂ)=c at E J0 cn pn ⊢
  generalize (Real.sinh (k L a*z):ℂ)=s at E J0 sn ⊢
  have H:c^2=s^2+1:=by linear_combination E
  constructor <;>field_simp [ofReal_ne_zero.mpr hl.ne',cn,sn,pn] <;>ring_nf <;>rw [H] <;>ring
#print axioms actual_mode_ratios
#print axioms actual_derivative_ratios
#print axioms actual_flux_difference_shapes
end AdS5CFT4.Gauge.CoulombDiskJost
