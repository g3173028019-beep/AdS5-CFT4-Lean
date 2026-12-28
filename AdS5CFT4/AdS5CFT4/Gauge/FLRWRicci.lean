import AdS5CFT4.Gauge.FLRWGeometry
/-! Actual boundary curvature of proper-time flat FLRW. Every
Ricci component is measured from true coordinate Γ derivatives,
not introduced as a perfect-fluid or homogeneous Einstein
equation. Lorentzian sign is retained; a(t) is arbitrary. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBLinear

theorem true_frw_gammaPart {a v:ℝ→ℝ}(ap:∀t,a t≠0)(dA:∀t,HasDerivAt a (v t) t)
    {x:X4}{w:ℝ}(dv:HasDerivAt v w (x 0))(b k i j:Ix4):
    actualGammaPart (frwMetric a) x b k i j=
      if b=0 then gammaTimeJet (a (x 0)) (v (x 0)) w k i j else 0:=by
  unfold actualGammaPart
  simp_rw [true_frw_connection (ap _) (dA _)]
  by_cases h:b=0
  · subst b
    simp only [shift,if_true]
    have D:HasDerivAt (fun t=>gammaModel (a t) (v t) k i j)
      (gammaTimeJet (a (x 0)) (v (x 0)) w k i j) (x 0+0):=by
      simpa using gamma_model_jet (ap _) (dA _) dv k i j
    exact (D.comp_const_add (x 0) 0).deriv
  · simp [shift,h,Ne.symm h]

def ricciModel(a v w:ℝ)(i j:Ix4):ℝ:=
  if i=0∧j=0 then -3*w/a
  else if i=j∧i≠0 then a*w+2*v^2 else 0

theorem true_frw_ricci {a v:ℝ→ℝ}(ap:∀t,a t≠0)(dA:∀t,HasDerivAt a (v t) t)
    {x:X4}{w:ℝ}(dv:HasDerivAt v w (x 0))(i j:Ix4):
    coordinateRicci (frwMetric a) x i j=ricciModel (a (x 0)) (v (x 0)) w i j:=by
  unfold coordinateRicci
  simp_rw [true_frw_connection (ap _) (dA _),true_frw_gammaPart ap dA dv]
  fin_cases i <;>fin_cases j <;>
    norm_num [Fin.sum_univ_succ,ricciModel,gammaModel,gammaTimeJet,Hubble] <;>
    field_simp [ap (x 0)] <;>ring

def mixedRicciModel(a v w:ℝ)(i:Ix4):ℝ:=
  if i=0 then 3*w/a else w/a+2*(v/a)^2

theorem true_frw_mixed_ricci {a v:ℝ→ℝ}(ap:∀t,a t≠0)(dA:∀t,HasDerivAt a (v t) t)
    {x:X4}{w:ℝ}(dv:HasDerivAt v w (x 0))(i j:Ix4):
    (∑k:Ix4,(frwMetric a x)⁻¹ i k*coordinateRicci (frwMetric a) x k j)=
      if i=j then mixedRicciModel (a (x 0)) (v (x 0)) w i else 0:=by
  have hn(k:Ix4):frwDiag a x k≠0:=by by_cases h:k=0 <;>simp [frwDiag,h,ap]
  have ID: (frwMetric a x)⁻¹=Matrix.diagonal (fun k=>(frwDiag a x k)⁻¹):=
    AdS5CFT4.Gauge.IIBLinear.GL.Static.diag_inv _ _ hn
  rw [ID]
  simp_rw [true_frw_ricci ap dA dv]
  simp [Matrix.diagonal_apply,ite_mul,Finset.sum_ite_eq',eq_comm]
  fin_cases i <;>fin_cases j <;>norm_num [frwDiag,mixedRicciModel,ricciModel] <;>
    field_simp [ap (x 0)] <;>ring

def scalarRicci(a v w:ℝ):ℝ:=∑i:Ix4,mixedRicciModel a v w i
theorem measured_scalar(a v w:ℝ):scalarRicci a v w=6*(w/a+(v/a)^2):=by
  norm_num [scalarRicci,mixedRicciModel,Fin.sum_univ_succ]
  ring

def mixedEinstein(a v w:ℝ)(i:Ix4):ℝ:=mixedRicciModel a v w i-scalarRicci a v w/2

theorem actual_Einstein_time(a v w:ℝ):mixedEinstein a v w 0= -3*(v/a)^2:=by
  rw [mixedEinstein,measured_scalar]
  simp [mixedRicciModel];ring

theorem actual_Einstein_space(a v w:ℝ)(i:Ix4)(hi:i≠0):
    mixedEinstein a v w i= -2*w/a-(v/a)^2:=by
  rw [mixedEinstein,measured_scalar]
  simp [mixedRicciModel,hi];ring

#print axioms true_frw_gammaPart
#print axioms true_frw_ricci
#print axioms true_frw_mixed_ricci
#print axioms actual_Einstein_time
#print axioms actual_Einstein_space
end AdS5CFT4.Gauge.FLRW
