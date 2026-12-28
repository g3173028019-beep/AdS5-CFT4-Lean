import AdS5CFT4.Gauge.CompactHyperBFDynamicSign
import Mathlib.MeasureTheory.Function.JacobianOneDim
/-! Actual measure-theoretic change of variables from the open
physical exterior (h,∞) to (0,1). No formal cutoff normalization.
The resulting finite positive time norm and negative spatial
quadratic form are measured in the original physical radial
coordinate. Standard Friedrichs/form-domain interpretation and
spectral existence of an exponentially growing mode are distinct. -/
noncomputable section
namespace AdS5CFT4.Gauge.CompactHyperBF
open Real Set Filter MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Localization.ReplicaBlackHole (f mass H hpos nonextreme)
theorem actual_inverse_radius {h r:ℝ}(hh:0<h)(hr:h<r):
    radius h (tvar h r)=r:=by
  have rp:=hh.trans hr
  unfold radius tvar
  rw [show 1-(1-h^2/r^2)=h^2/r^2 by ring,sqrt_div (sq_nonneg _),sqrt_sq hh.le,sqrt_sq rp.le]
  field_simp [hh.ne',rp.ne']
theorem actual_radius_image {h:ℝ}(hh:0<h):
    radius h '' Ioo (0:ℝ) 1=Ioi h:=by
  ext r
  constructor
  · rintro ⟨t,ht,rfl⟩;exact radius_ext hh ht.1 ht.2
  · intro hr
    refine ⟨tvar h r,⟨tvar_pos hh hr,?_⟩,actual_inverse_radius hh hr⟩
    unfold tvar
    have P:0<h^2/r^2:=by positivity [hh,hh.trans hr]
    linarith
theorem actual_radius_inj {h:ℝ}(hh:0<h):InjOn (radius h) (Ioo (0:ℝ) 1):=by
  intro a ha b hb E
  have J:=congrArg (tvar h) E
  rwa [actual_t_inverse hh ha.2,actual_t_inverse hh hb.2] at J
theorem actual_physical_substitution {h:ℝ}(hh:0<h)(g:ℝ→ℝ):
    (IntegrableOn g (Ioi h)↔Integrable (fun t=>g (radius h t)*radiusD h t) μ) ∧
      (∫r in Ioi h,g r)=(∫t,g (radius h t)*radiusD h t ∂μ):=by
  have D(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):HasDerivWithinAt (radius h) (radiusD h t) (Ioo 0 1) t:=
    (actual_radius_jet hh ht.2).hasDerivWithinAt
  have E:(fun t=>|radiusD h t| • g (radius h t))=ᵐ[μ]
      (fun t=>g (radius h t)*radiusD h t):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    have P:0<radiusD h t:=by unfold radiusD;positivity [radius_pos hh ht.2,ht.2]
    simp [abs_of_pos P,smul_eq_mul,mul_comm]
  constructor
  · rw [←actual_radius_image hh,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo D (actual_radius_inj hh)]
    exact integrable_congr E
  · rw [←actual_radius_image hh,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo D (actual_radius_inj hh)]
    exact integral_congr_ae E

theorem physical_negative_finite_norm {h:ℝ}(hh:0<h)(he:0<A h)(hc:h<1):
    let s:=exponent h
    IntegrableOn (radialTime h s) (Ioi h) ∧ 0<(∫r in Ioi h,radialTime h s r) ∧
      IntegrableOn (square (mass h) (dynamicField h s)) (Ioi h) ∧
      (∫r in Ioi h,square (mass h) (dynamicField h s) r)<0:=by
  let s:=exponent h
  obtain ⟨hs,IT,PT,IS,NS⟩:=actual_negative_weighted_form hh he hc
  have E:(fun t=>radialTime h s (radius h t)*radiusD h t)=ᵐ[μ] timeNorm h s:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    exact actual_measured_time hh ht.1 ht.2 he hc s
  have F:(fun t=>square (mass h) (dynamicField h s) (radius h t)*radiusD h t)=ᵐ[μ]
      (fun t=>grad h s t+potential h s t):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    exact actual_measured_square hh ht.1 ht.2 he hc s
  obtain ⟨TN,TV⟩:=actual_physical_substitution hh (radialTime h s)
  obtain ⟨SN,SV⟩:=actual_physical_substitution hh (square (mass h) (dynamicField h s))
  exact ⟨TN.mpr (IT.congr E.symm),by rw [TV,integral_congr_ae E];exact PT,
    SN.mpr (IS.congr F.symm),by rw [SV,integral_congr_ae F];exact NS⟩
theorem every_cold_q_finite_norm {q:ℝ}(hq:1<q):
    let h:=H q
    let s:=exponent h
    IntegrableOn (radialTime h s) (Ioi h) ∧ 0<(∫r in Ioi h,radialTime h s r) ∧
      IntegrableOn (square (mass h) (dynamicField h s)) (Ioi h) ∧
      (∫r in Ioi h,square (mass h) (dynamicField h s) r)<0:=by
  have qp:0<q:=by linarith
  have hh:=hpos qp
  have M:mass (H q)<0:=(actual_q_mass_sign qp).2.1.mpr hq
  have hc:H q<1:=by
    unfold mass at M
    have N:=neg_of_mul_neg_right M (sq_nonneg (H q))
    nlinarith [sq_nonneg (H q-1)]
  exact physical_negative_finite_norm hh (nonextreme qp) hc
#print axioms actual_physical_substitution
#print axioms physical_negative_finite_norm
#print axioms every_cold_q_finite_norm
end AdS5CFT4.Gauge.CompactHyperBF
