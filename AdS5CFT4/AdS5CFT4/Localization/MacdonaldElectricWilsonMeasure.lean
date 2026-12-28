import AdS5CFT4.Localization.MacdonaldElectricReturn
import AdS5CFT4.Localization.MacdonaldElectricPoch
/-! # Physical electric insertions in the actual one-relative-angle integral
The conjugate fundamental and symmetric characters become the genuine
squared norms at relative eigenvalue z. Normalized integration of the
original compact Pochhammer weight gives the computed constant terms.
The common center cancels for these neutral character pairs. -/
open LaurentPolynomial Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.MacdonaldLine
open DefectIndexTheta
theorem eval_phase_pow(x:ℝ)(d:ℤ):evalCircle x (T d)=phase x^d:=by
  unfold evalCircle
  rw [eval₂_T,Units.val_zpow_eq_zpow_val]
  rfl
theorem eval_wilson_one(x:ℝ):
    evalCircle x wilsonOnePoly=(‖1+phase x‖^2:ℝ):=by
  have H:phase x* (phase x)⁻¹=1:=mul_inv_cancel₀ (Complex.exp_ne_zero _)
  have E:((‖1+phase x‖^2:ℝ):ℂ)=(1+phase x)*conj (1+phase x):=by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [E,wilsonOnePoly,fMode,map_add,map_add,eval_C,eval_phase_pow,eval_phase_pow]
  simp only [zpow_one,zpow_neg,zpow_one,map_add,map_one,phase_conj]
  norm_num
  linear_combination -H
theorem eval_wilson_two(x:ℝ):
    evalCircle x wilsonTwoPoly=(‖1+phase x+(phase x)^2‖^2:ℝ):=by
  have H:phase x* (phase x)⁻¹=1:=mul_inv_cancel₀ (Complex.exp_ne_zero _)
  have E:((‖1+phase x+(phase x)^2‖^2:ℝ):ℂ)=(1+phase x+(phase x)^2)*conj (1+phase x+(phase x)^2):=by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [E,wilsonTwoPoly]
  simp only [map_add,map_mul,eval_C,fMode,eval_phase_pow,zpow_one,zpow_neg,zpow_ofNat,
    map_pow,map_one,phase_conj,inv_pow]
  norm_num
  linear_combination -(2+phase x+(phase x)⁻¹+phase x*(phase x)⁻¹)*H

def rootWeight(q:ℝ)(m:ℕ)(x:ℝ):ℂ:=
    poch (q:ℂ) (phase x)/poch (q:ℂ) (phase x*(q:ℂ)^(m+1))*
      (poch (q:ℂ) (phase x)⁻¹/poch (q:ℂ) ((phase x)⁻¹*(q:ℂ)^(m+1)))
def wilsonPair(q:ℝ)(m:ℕ)(k:ℕ):ℂ:=
    (∫x,rootWeight q m x*(‖if k=1 then (1+phase x) else (1+phase x+(phase x)^2)‖^2:ℝ) ∂SchurGas.circle)/
      (∫x,rootWeight q m x ∂SchurGas.circle)
theorem physical_fund_pair{q:ℝ}(hq:0<q)(hq1:q<1)(m:ℕ):
    wilsonPair q m 1=((measured1 q m:ℝ):ℂ):=by
  unfold wilsonPair measured1 vacuumCT
  simp only [ite_true]
  have E(x:ℝ):rootWeight q m x=evalCircle x (compactWeight q (m+1)):=
    (measured_weight_poch hq hq1 x m).symm
  simp_rw [E,←eval_wilson_one,←map_mul,eval_actual_ct]
  push_cast
  rfl
theorem physical_sym_pair{q:ℝ}(hq:0<q)(hq1:q<1)(m:ℕ):
    wilsonPair q m 2=((measured2 q m:ℝ):ℂ):=by
  unfold wilsonPair measured2 vacuumCT
  simp only [show (2:ℕ)≠1 by decide,ite_false]
  have E(x:ℝ):rootWeight q m x=evalCircle x (compactWeight q (m+1)):=
    (measured_weight_poch hq hq1 x m).symm
  simp_rw [E,←eval_wilson_two,←map_mul,eval_actual_ct]
  push_cast
  rfl
#print axioms physical_fund_pair
#print axioms physical_sym_pair
end AdS5CFT4.Localization.MacdonaldLine
