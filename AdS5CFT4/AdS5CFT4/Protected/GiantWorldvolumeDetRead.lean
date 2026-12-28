import AdS5CFT4.Protected.GiantWorldvolumeFluctMetric
import AdS5CFT4.Protected.GiantWorldvolumeStarDet

/-! Specialize the actual full Lorentz determinant jet to the
physical induced matrix. The three angular spatial diagonal
entries contribute the actual full norm of each spatial gradient;
first-order time/space mixing contributes c⁴ |∇ψ|². -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Real Matrix Finset
open scoped Classical

def spatialTimeKin(k:LocalMode):ℝ:=dot (k.dY 0) (k.dY 0)+k.dchi 0^2
def spatialGradientKin(k:LocalMode):ℝ:=∑i:Fin 3,(dot (k.dY i.succ) (k.dY i.succ)+k.dchi i.succ^2)
def azimuthGradient(k:LocalMode):ℝ:=∑i:Fin 3,k.dpsi i.succ^2

def negativeGiantDet(s c h v R dt ds P:ℝ):Data:=
 let S:=s^2
 let t1:=-2*s*c*h+2*c^2*v
 let t2:=-R+dt+c^2*v^2-4*s*c*h*v+(s^2-c^2)*h^2
 let s1:=2*s*c*h
 ⟨S^4,S^3*(3*s1-t1),S^3*(3*(c^2-s^2)*h^2+ds+c^2*P-t2)+
  3*S^2*s1^2-3*S^2*s1*t1+S^2*c^4*P⟩

lemma metric_star_form(θ:ℝ)(k:LocalMode):
 metricData θ k=starData (sin θ^2) (-2*sin θ*cos θ*k.chi+2*cos θ^2*k.dpsi 0) ((metricData θ k 0 0).c)
  (2*sin θ*cos θ*k.chi) (fun i=>cos θ^2*k.dpsi i.succ)
  (fun i=>(metricData θ k 0 i.succ).c) (fun i=>(metricData θ k i.succ 0).c)
  (fun i j=>(metricData θ k i.succ j.succ).c):=by
 funext i j
 fin_cases i <;>fin_cases j <;>simp [metricData,starData,ti,gi] <;>ring_nf <;>simp

theorem actual_giant_det_data(θ:ℝ)(k:LocalMode):
 jneg (det4Data (metricData θ k))=negativeGiantDet (sin θ) (cos θ) k.chi (k.dpsi 0) (dot k.Y k.Y)
  (spatialTimeKin k) (spatialGradientKin k) (azimuthGradient k):=by
 rw [metric_star_form,actual_star_det]
 simp [negativeStarDet,negativeGiantDet,metricData,spatialTimeKin,spatialGradientKin,azimuthGradient,ti,gi,Fin.sum_univ_succ] <;>ring_nf <;>simp

theorem actual_negative_det_jet(θ:ℝ)(k:LocalMode):
 Jet (fun t=>-Matrix.det (fun i j=>metric θ k t i j:Matrix (Fin 4) (Fin 4) ℝ))
  (negativeGiantDet (sin θ) (cos θ) k.chi (k.dpsi 0) (dot k.Y k.Y) (spatialTimeKin k) (spatialGradientKin k) (azimuthGradient k)):=by
 rw [←actual_giant_det_data]
 exact jet_neg (jet_det4 _ _ (fun i j=>actual_metric_jet θ k i j))

#print axioms actual_giant_det_data
#print axioms actual_negative_det_jet
end AdS5CFT4.Protected.GiantFluct
