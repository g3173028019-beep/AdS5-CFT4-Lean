import AdS5CFT4.Protected.GiantWorldvolumeGaugeDet
import AdS5CFT4.Protected.GiantWorldvolumeQuadraticDBI

/-! The actual original gauge-plus-scalar DBI second derivative on
an interior spherical D3. Symmetric scalar perturbation and
antisymmetric abelian gauge strength coexist before determinant
expansion. The pure gauge quadratic is ½(E²−B²), independent
of the giant radius; the mixed terms are exactly absent.
Constant axion can add a topological term (set zero here);
C₂=B₂=0 background and the same leading C₄ probe action. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Real Matrix

def gaugeMetric(θ:ℝ)(k:LocalMode)(E B:Fin 3→ℝ)(t:ℝ)(i j:Fin 4):ℝ:=metric θ k t i j+t*fieldStrength E B i j

def gaugeMetricData(θ:ℝ)(k:LocalMode)(E B:Fin 3→ℝ)(i j:Fin 4):Data:=jadd (metricData θ k i j) ⟨0,fieldStrength E B i j,0⟩

lemma actual_gaugeMetric_jet(θ:ℝ)(k:LocalMode)(E B:Fin 3→ℝ)(i j:Fin 4):
 Jet (fun t=>gaugeMetric θ k E B t i j) (gaugeMetricData θ k E B i j):=by
 have H:=jet_add (actual_metric_jet θ k i j) (jet_mul jet_id (jet_const (fieldStrength E B i j)))
 simpa [gaugeMetric,gaugeMetricData,jmul,jconst] using H

theorem gaugeGiant_det_data(θ:ℝ)(k:LocalMode)(E B:Fin 3→ℝ):
 jneg (det4Data (gaugeMetricData θ k E B))=jadd (negativeGiantDet (sin θ) (cos θ) k.chi (k.dpsi 0)
  (dot k.Y k.Y) (spatialTimeKin k) (spatialGradientKin k) (azimuthGradient k)) (gaugeCorrection (sin θ^2) E B):=by
 unfold gaugeMetricData
 rw [metric_star_form,←gaugeStarData_read,actual_gauge_det]
 -- the purely symmetric part has its independently checked physical determinant
 have H:=actual_giant_det_data θ k
 rw [metric_star_form,actual_star_det] at H
 rw [H]

def gaugeAction(θ:ℝ)(k:LocalMode)(E B:Fin 3→ℝ)(t:ℝ):ℝ:=wz θ k t-
 sqrt (-Matrix.det (fun i j=>gaugeMetric θ k E B t i j:Matrix (Fin 4) (Fin 4) ℝ))

def gaugeQuadratic(E B:Fin 3→ℝ):ℝ:=(sq3 E-sq3 B)/2

def gaugeActionDataAbstract(s c h v R dt ds P:ℝ)(E B:Fin 3→ℝ):Data:=
 jsub ⟨s^4,s^4*v+4*s^3*c*h,(6*s^2*c^2-2*s^4)*h^2+4*s^3*c*h*v⟩
  (jsqrt (jadd (negativeGiantDet s c h v R dt ds P) (gaugeCorrection (s^2) E B)))

theorem gauge_action_additivity(s c h v R dt ds P:ℝ)(E B:Fin 3→ℝ)(hs:0<s):
 gaugeActionDataAbstract s c h v R dt ds P E B=jadd (actionDataAbstract s c h v R dt ds P) ⟨0,0,gaugeQuadratic E B⟩:=by
 simp only [gaugeActionDataAbstract,actionDataAbstract,jsub,jadd,jneg,jsqrt,gaugeCorrection,negativeGiantDet,gaugeQuadratic,zero_add,add_zero]
 rw [show sqrt ((s^2)^4)=s^4 by rw [show (s^2)^4=(s^4)^2 by ring,sqrt_sq (by positivity)]]
 congr 1 <;>field_simp [hs.ne'] <;>ring

theorem actual_gauge_action_jet(θ:ℝ)(k:LocalMode)(E B:Fin 3→ℝ)(hs:0<sin θ):
 Jet (gaugeAction θ k E B) ⟨0,sin θ^2*k.dpsi 0,quadraticDensity θ k+gaugeQuadratic E B⟩:=by
 have H:=jet_neg (jet_det4 _ _ (fun i j=>actual_gaugeMetric_jet θ k E B i j))
 rw [gaugeGiant_det_data] at H
 have D:=jet_sub (actual_wz_jet θ k) (jet_sqrt H (by unfold jadd negativeGiantDet gaugeCorrection;positivity))
 change Jet (gaugeAction θ k E B) (gaugeActionDataAbstract (sin θ) (cos θ) k.chi (k.dpsi 0) (dot k.Y k.Y)
   (spatialTimeKin k) (spatialGradientKin k) (azimuthGradient k) E B) at D
 rw [gauge_action_additivity _ _ _ _ _ _ _ _ _ _ hs,actual_abstract_quadratic _ _ _ _ _ _ _ _ hs (sin_sq_add_cos_sq θ)] at D
 simpa [jadd,quadraticDensity] using D

theorem actual_gauge_quadratic(θ:ℝ)(k:LocalMode)(E B:Fin 3→ℝ)(hs:0<sin θ):
 deriv (deriv (gaugeAction θ k E B)) 0=2*(quadraticDensity θ k+gaugeQuadratic E B):=
 (actual_gauge_action_jet θ k E B hs).second.deriv

#print axioms actual_gauge_action_jet
#print axioms actual_gauge_quadratic
end AdS5CFT4.Protected.GiantFluct
