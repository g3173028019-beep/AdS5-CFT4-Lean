import AdS5CFT4.Gauge.TensorHorizonFirstLevels
import Mathlib.Analysis.Complex.RealDeriv
/-! Pull the verified analytic local modes back to the actual
positive dimensionless radius s=H/r, with the correct two derivative
signs. The original complex-momentum EF row itself then vanishes. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Complex PowerSeries
open scoped PowerSeries
def radialValue (Y:ℂ⟦X⟧) (s:ℝ):ℂ:=seriesValue Y ((1-s:ℝ):ℂ)
def radialD (Y:ℂ⟦X⟧) (s:ℝ):ℂ:= -radialValue (derivative Y) s
def radialDD (Y:ℂ⟦X⟧) (s:ℝ):ℂ:=radialValue (derivative (derivative Y)) s
theorem actual_local_EF_radial {n:ℕ} (κ:ℂ) (Y:ℂ⟦X⟧)
    (E:residual (horizonQ n) κ Y=0):
    ∃ε:ℝ,0<ε ∧ ∀s:ℝ,0<s→|1-s|<ε→
      HasDerivAt (radialValue Y) (radialD Y s) s ∧
      HasDerivAt (radialD Y) (radialDD Y s) s ∧
      complexEF (horizonQ n) κ s (radialValue Y s) (radialD Y s) (radialDD Y s)=0:=by
  obtain ⟨ε,ep,H⟩:=actual_local_horizon_solution κ Y E
  refine ⟨ε,ep,?_⟩
  intro s hs hz
  have h:‖((1-s:ℝ):ℂ)‖<ε:=by rw [Complex.norm_real,Real.norm_eq_abs];exact hz
  obtain ⟨A,B,C0⟩:=H ((1-s:ℝ):ℂ) h
  have V:HasDerivAt (fun t:ℝ=>1-t) (-1:ℝ) s:=by
    simpa only [id_eq] using (hasDerivAt_id' s).const_sub 1
  have D1:HasDerivAt (radialValue Y) (radialD Y s) s:=by
    change HasDerivAt (fun t:ℝ=>seriesValue Y ((1-t:ℝ):ℂ)) (-seriesValue (derivative Y) ((1-s:ℝ):ℂ)) s
    simpa only [Function.comp_def,neg_smul,one_smul] using A.comp_ofReal.scomp s V
  have D2:HasDerivAt (radialD Y) (radialDD Y s) s:=by
    change HasDerivAt (fun t:ℝ=> -seriesValue (derivative Y) ((1-t:ℝ):ℂ)) (seriesValue (derivative (derivative Y)) ((1-s:ℝ):ℂ)) s
    simpa only [Function.comp_def,Pi.neg_apply,neg_smul,one_smul,neg_neg] using (B.comp_ofReal.scomp s V).fun_neg
  have W:=complex_horizon_row (q:=horizonQ n) (κ:=κ) hs
    (radialValue Y s) (radialValue (derivative Y) s) (radialDD Y s)
  change (s:ℂ)*complexEF (horizonQ n) κ s (radialValue Y s) (radialD Y s) (radialDD Y s)=_ at W
  change P ((1-s:ℝ):ℂ)*radialDD Y s+Q (horizonQ n) ((1-s:ℝ):ℂ)*radialValue (derivative Y) s+
      R (horizonQ n) κ ((1-s:ℝ):ℂ)*radialValue Y s=0 at C0
  rw [C0] at W
  exact ⟨D1,D2,(mul_eq_zero.mp W).resolve_left (ofReal_ne_zero.mpr hs.ne')⟩
#print axioms actual_local_EF_radial
end AdS5CFT4.Gauge.TensorMomentum.Frobenius

