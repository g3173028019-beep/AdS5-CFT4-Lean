import AdS5CFT4.Gauge.STULongUVOperator
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
private theorem uv_neg_sq {R:Type*} [CommRing R](t:R):(-t)^2=t^2:=by ring
private theorem uv_neg_four {R:Type*} [CommRing R](t:R):(-t)^4=t^4:=by ring
theorem b_uv_even(Q:Charge)(t:ℝ)(i:N):bUV Q (-t) i=bUV Q t i:=by simp [bUV,uv_neg_sq,uv_neg_four]
theorem p_uv_even(Q:Charge)(t:ℝ):pUV Q (-t)=pUV Q t:=by simp [pUV,b_uv_even]
theorem a_uv_even(Q:Charge)(M t:ℝ):aUV Q M (-t)=aUV Q M t:=by simp [aUV,p_uv_even,uv_neg_sq,uv_neg_four]
theorem pair_uv_even(Q:Charge)(t:ℝ):pairUV Q (-t)=pairUV Q t:=by simp [pairUV,b_uv_even]
theorem c_uv_even(Q:Charge)(t:ℝ):cUV Q (-t)=cUV Q t:=by simp [cUV,b_uv_even]
theorem alpha_uv_even(Q:Charge)(M t:ℝ):αUV Q M (-t)=αUV Q M t:=by simp [αUV,pair_uv_even,a_uv_even,uv_neg_sq,uv_neg_four]
theorem gamma_uv_even(Q:Charge)(t:ℝ):γUV Q (-t)=γUV Q t:=by simp [γUV,pair_uv_even,p_uv_even]
theorem actual_uv_coeff_even(Q:Charge)(M t:ℝ):
    physicalUV Q M (-t)=physicalUV Q M t∧aHatUV Q M (-t)=aHatUV Q M t∧gHatUV Q (-t)=gHatUV Q t:=by
  exact ⟨by simp only [physicalUV,a_uv_even,p_uv_even,alpha_uv_even,gamma_uv_even,c_uv_even,b_uv_even],
    by simp [aHatUV,a_uv_even,uv_neg_sq,uv_neg_four],by simp [gHatUV,p_uv_even,uv_neg_sq,uv_neg_four]⟩
theorem uv_hat_source_even(J:HorCoeff)(A G t:ℂ)(F:FourierFields):
    uvHatSource J A G (-t) F=uvHatSource J A G t F:=by simp [uvHatSource,uvHatQForce,uv_neg_sq,uv_neg_four]
theorem uv_hat_metric_even(J:HorCoeff)(A G t s k:ℂ)(a:State15):
    uvHatMetric J A G (-t) s k a=uvHatMetric J A G t s k a:=by simp only [uvHatMetric,uv_hat_source_even]
theorem uv_hat_bacc_even(J:HorCoeff)(t:ℂ)(F:FourierFields)(d:TripleC):
    uvHatBAccel J (-t) F d=uvHatBAccel J t F d:=by simp [uvHatBAccel,uvHatBForce,uvHatQForce,uvFreq,uv_neg_sq,uv_neg_four]
theorem uv_hat_xacc_even(J:HorCoeff)(t:ℂ)(F:FourierFields)(d:TripleC)(i:N):
    uvHatXAccel J (-t) F d i=uvHatXAccel J t F d i:=by simp [uvHatXAccel,uvHatXForce,uvHatQForce,uvFreq,uv_neg_sq,uv_neg_four]
theorem uv_hat_qacc_even(J:HorCoeff)(t:ℂ)(F:FourierFields)(i:N):
    uvHatQAccel J (-t) F i=uvHatQAccel J t F i:=by simp [uvHatQAccel,uvFreq,uv_neg_sq,uv_neg_four]
theorem uv_hat_rhs_even(J:HorCoeff)(A G t s k:ℂ)(a:State15):
    uvHatRHS J A G (-t) s k a=uvHatRHS J A G t s k a:=by
  simp [uvHatRHS,uv_hat_metric_even,uv_hat_bacc_even,uv_hat_xacc_even,uv_hat_qacc_even,uv_neg_sq,uv_neg_four]
theorem physical_uv_rhs_even(Q:Charge)(h:ℝ)(s k:ℂ)(t:ℝ)(a:State15):
    physicalUVRHS Q h s k (-t) a=physicalUVRHS Q h s k t a:=by
  obtain ⟨J,A,G⟩:=actual_uv_coeff_even Q (horizonM Q h) t
  simp only [physicalUVRHS,J,A,G,ofReal_neg,uv_hat_rhs_even]
theorem actual_uv_operator_even(Q:Charge)(h:ℝ)(s k:ℂ)(t:ℝ):
    uvRankOperator Q h s k (-t)=uvRankOperator Q h s k t:=by
  simp only [uvRankOperator,physical_uv_rhs_even]
#print axioms actual_uv_coeff_even
#print axioms actual_uv_operator_even
end AdS5CFT4.Gauge.STULongDual
