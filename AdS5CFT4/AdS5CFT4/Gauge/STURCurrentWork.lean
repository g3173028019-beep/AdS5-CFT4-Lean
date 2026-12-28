import AdS5CFT4.Gauge.STURCurrentMoment
/-! Actual vacuum transverse solution at arbitrary positive Euclidean
frequency. The dimension-two source coefficient is its true integrated
quadratic action tangent, independent of frequency. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrent
open Real Set Filter MeasureTheory
open AdS4CFT3.DistantDiskFLM.DiracBessel
open AdS5CFT4.Gauge.RCurrentOPE AdS5CFT4.Protected.BoundaryPhoton

def work (q z:ℝ):ℝ:=z*((slope q z)^2+q^2*(profile q z)^2)

theorem true_work {q z:ℝ}(hq:0<q)(hz:0<z):
    work q z=q*weight (q*z):=by
  unfold work weight
  rw [slope_matches hq hz,profile_matches hq hz]
  unfold P
  ring

theorem source_action_moment {q:ℝ}(hq:0<q):
    IntegrableOn (work q) (Ioi (0:ℝ)) ∧
    (∫z in Ioi (0:ℝ),work q z)=1:=by
  have A:IntegrableOn (fun z=>weight (q*z)) (Ioi (0:ℝ)):=
    (integrableOn_Ioi_comp_mul_left_iff weight 0 hq).mpr (by simpa using true_moment.1)
  have J:IntegrableOn (fun z=>q*weight (q*z)) (Ioi (0:ℝ)):=A.const_mul q
  refine ⟨J.congr_fun (fun z hz=>(true_work hq hz).symm) measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun z hz=>true_work hq hz),
      integral_const_mul,integral_comp_mul_left_Ioi weight 0 hq,mul_zero,true_moment.2]
  simp only [smul_eq_mul]
  field_simp [hq.ne']

/-- A common linear variation of the actual radial and clock weights
gives this real finite fixed-vacuum-profile tangent. The full on-shell
asymptotic requires matching the receding IR solution and metric
constraint, treated separately. -/
def densityTangent (G a q z:ℝ):ℝ:=a/(32*π*G)*work q z
def actionTangent (G a q:ℝ):ℝ:=∫z in Ioi (0:ℝ),densityTangent G a q z
def responseTangent (G a q:ℝ):ℝ:=2*actionTangent G a q

theorem actual_response {q:ℝ}(hq:0<q)(G a:ℝ):
    IntegrableOn (densityTangent G a q) (Ioi (0:ℝ)) ∧
    responseTangent G a q=a/(16*π*G):=by
  unfold densityTangent
  refine ⟨(source_action_moment hq).1.const_mul _,?_⟩
  unfold responseTangent actionTangent densityTangent
  rw [integral_const_mul,(source_action_moment hq).2]
  ring

#print axioms source_action_moment
#print axioms actual_response
end AdS5CFT4.Gauge.STURCurrent
