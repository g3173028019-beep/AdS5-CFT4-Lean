import AdS5CFT4.Localization.CurvatureNotebookWeakBinding
import AdS5CFT4.Localization.CurvatureWeakMeasuredProduct
import AdS5CFT4.Localization.CurvatureJetReciprocal
/-! Actual g→0 on the positive finite-angle domain of the
original author-normalized source. All nine terms and all
Bessel modes enter the true measured continuous remainder.
The original two-loop coefficient is not assigned as a limit. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureNotebook
open AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (circle2)
open AdS5CFT4.Localization.CurvatureNotebookBessel
  (actualNBIntegral actual_original_source_integral radius_pos)
open AdS5CFT4.Localization.CurvatureTiltKernel (constant)
open AdS5CFT4.Localization.CurvatureAngle (twoLoop actual_two_loop_curvature)

theorem actual_weak_integral_limit(φ:ℝ)(H:|φ|<π):
    Tendsto (fun g:ℝ=>actualNBIntegral g φ/(g:ℂ)^4) (𝓝[>] (0:ℝ))
      (𝓝 (twoLoop φ:ℂ)):=by
  have P:=measured_product_limit (plusExpansion φ H) (tiltExpansion radiusB φ) radius_pos
    (plus_res0 φ paramP) (plus_res1 φ paramP) (plus_res2 φ paramP)
  have M:=measured_product_limit (minusExpansion φ H) (tiltMinusExpansion radiusB φ) radius_pos
    (minus_res0 φ paramP) (minus_res1 φ paramP) (minus_res2 φ paramP)
  have Z:=measured_product_limit (zeroExpansion φ H) (gammaExpansion radiusB) radius_pos
    (zero_res0 φ paramP) (zero_res1 φ paramP) (zero_res2 φ paramP)
  have L:=((P.add M).add Z).const_mul (-I/2)
  have EQ:sourceCoeff φ paramP (constant φ) (ca φ) (cb φ)
      (constant φ) (-ca φ) (cb φ) gammaConstant 0 gammaSecond=(twoLoop φ:ℂ):=
    source_two_loop_readout φ _ _ _ _ _
  change Tendsto (fun g:ℝ=>(-I/2)*(((∫p,plusWeak φ g p*tiltK φ g p ∂circle2)/(g:ℂ)^2+
       (∫p,minusWeak φ g p*tiltMinusK φ g p ∂circle2)/(g:ℂ)^2)+
       (∫p,zeroWeak φ g p*gammaK g p ∂circle2)/(g:ℂ)^2))
       (𝓝[>] (0:ℝ)) (𝓝 (sourceCoeff φ paramP (constant φ) (ca φ) (cb φ)
          (constant φ) (-ca φ) (cb φ) gammaConstant 0 gammaSecond)) at L
  rw [EQ] at L
  apply L.congr'
  filter_upwards [near_radius radius_pos,self_mem_nhdsWithin] with g G Pos
  have Gpos:0<g:=Pos
  have A:Integrable (fun p=>plusWeak φ g p*tiltK φ g p) circle2:=
    circle_integrable ((expansion_slice_value_cont (plusExpansion φ H) g G).mul
      (expansion_slice_value_cont (tiltExpansion radiusB φ) g G))
  have B:Integrable (fun p=>minusWeak φ g p*tiltMinusK φ g p) circle2:=
    circle_integrable ((expansion_slice_value_cont (minusExpansion φ H) g G).mul
      (expansion_slice_value_cont (tiltMinusExpansion radiusB φ) g G))
  have C:Integrable (fun p=>zeroWeak φ g p*gammaK g p) circle2:=
    circle_integrable ((expansion_slice_value_cont (zeroExpansion φ H) g G).mul
      (expansion_slice_value_cont (gammaExpansion radiusB) g G))
  have AB:Integrable (fun p=>plusWeak φ g p*tiltK φ g p+minusWeak φ g p*tiltMinusK φ g p) circle2:=A.add B
  rw [actual_original_source_integral g φ Gpos H]
  simp_rw [actual_weak_source_density φ g _ Gpos H G]
  unfold weakDensity
  rw [integral_add AB C,integral_add A B]
  field_simp [Complex.ofReal_ne_zero.mpr Gpos.ne']

theorem actual_ordered_curvature_weak:
    Tendsto (fun φ:ℝ=>(twoLoop φ:ℂ)/(φ:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 4):=by
  have H:=Complex.continuous_ofReal.continuousAt.tendsto.comp actual_two_loop_curvature
  simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat] using H

#print axioms actual_weak_integral_limit
#print axioms actual_ordered_curvature_weak
end AdS5CFT4.Localization.CurvatureNotebook
