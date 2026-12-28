import AdS5CFT4.Localization.WilsonFiniteLengthChart
/-! Actual S³ embedding of the finite rotating saddle, regular in
the turning chart. Verify the induced Gram directly from the
four real coordinates, rather than treating (131–132) as only a
formal input. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.WilsonFiniteLength

def orb(e a t:ℝ):ℝ:=Real.sqrt (S e a)*Real.cos t
def orbD(e a t:ℝ):ℝ:= -Real.sqrt (S e a)*Real.sin t
def spatialArc(e a t:ℝ):ℝ:=∫x in (0:ℝ)..t,sC e a x
def internalArc(e a t:ℝ):ℝ:=∫x in (0:ℝ)..t,tC e a x
def point(e a τ t:ℝ):Fin 4→ℝ:=
  ![orb e a t*Real.cos (gam e*τ),orb e a t*Real.sin (gam e*τ),
    rho e a t*Real.cos (internalArc e a t),rho e a t*Real.sin (internalArc e a t)]
def tauVel(e a τ t:ℝ):Fin 4→ℝ:=
  ![-orb e a t*Real.sin (gam e*τ)*gam e,orb e a t*Real.cos (gam e*τ)*gam e,0,0]
def chartVel(e a τ t:ℝ):Fin 4→ℝ:=
  ![orbD e a t*Real.cos (gam e*τ),orbD e a t*Real.sin (gam e*τ),
    rhoD e a t*Real.cos (internalArc e a t)-rho e a t*Real.sin (internalArc e a t)*tC e a t,
    rhoD e a t*Real.sin (internalArc e a t)+rho e a t*Real.cos (internalArc e a t)*tC e a t]
def dot4(x y:Fin 4→ℝ):ℝ:=∑i,x i*y i

lemma orb_actual(e a t:ℝ):HasDerivAt (orb e a) (orbD e a t) t:=by
  unfold orb orbD
  convert (Real.hasDerivAt_cos t).const_mul (Real.sqrt (S e a)) using 1 <;> first | rfl | ring
lemma orb_sq{e a:ℝ}(V:Valid e a)(t:ℝ):orb e a t^2=S e a*Real.cos t^2:=by
  unfold orb
  rw [mul_pow,Real.sq_sqrt (S_pos V).le]
lemma orb_rho{e a:ℝ}(V:Valid e a)(t:ℝ):orb e a t^2+rho e a t^2=1:=by
  rw [orb_sq V,rho_sq V]
  unfold S
  linear_combination (1-e*a)*(Real.sin_sq_add_cos_sq t)

lemma arc_actual{e a:ℝ}(V:Valid e a)(t:ℝ):HasDerivAt (spatialArc e a) (sC e a t) t:=
  intervalIntegral.integral_hasDerivAt_right ((sC_cont V).intervalIntegrable _ _) (sC_cont V).stronglyMeasurable.stronglyMeasurableAtFilter (sC_cont V).continuousAt
lemma phase_actual{e a:ℝ}(V:Valid e a)(t:ℝ):HasDerivAt (internalArc e a) (tC e a t) t:=
  intervalIntegral.integral_hasDerivAt_right ((tC_cont V).intervalIntegrable _ _) (tC_cont V).stronglyMeasurable.stronglyMeasurableAtFilter (tC_cont V).continuousAt

lemma point_unit{e a:ℝ}(V:Valid e a)(τ t:ℝ):dot4 (point e a τ t) (point e a τ t)=1:=by
  simp [dot4,point,Fin.sum_univ_four]
  linear_combination orb_rho V t+orb e a t^2*(Real.sin_sq_add_cos_sq (gam e*τ))+rho e a t^2*(Real.sin_sq_add_cos_sq (internalArc e a t)) 

lemma tau_actual(e a τ t:ℝ)(i:Fin 4):
    HasDerivAt (fun v:ℝ=>point e a v t i) (tauVel e a τ t i) τ:=by
  have C:HasDerivAt (fun x:ℝ=>gam e*x) (gam e) τ:=by simpa using (hasDerivAt_id' τ).const_mul (gam e)
  have U:=C.cos
  have W:=C.sin
  fin_cases i
  · simpa [point,tauVel,mul_assoc] using U.const_mul (orb e a t)
  · simpa [point,tauVel,mul_assoc] using W.const_mul (orb e a t)
  · simpa [point,tauVel] using (hasDerivAt_const τ (rho e a t*Real.cos (internalArc e a t)))
  · simpa [point,tauVel] using (hasDerivAt_const τ (rho e a t*Real.sin (internalArc e a t)))

lemma chart_actual{e a:ℝ}(V:Valid e a)(τ t:ℝ)(i:Fin 4):
    HasDerivAt (fun v:ℝ=>point e a τ v i) (chartVel e a τ t i) t:=by
  have H:=phase_actual V t
  have R:=rho_actual V t
  fin_cases i
  · simpa [point,chartVel] using (orb_actual e a t).mul_const (Real.cos (gam e*τ))
  · simpa [point,chartVel] using (orb_actual e a t).mul_const (Real.sin (gam e*τ))
  · convert R.mul H.cos using 1 <;> first | rfl | simp [point,chartVel] <;> ring
  · convert R.mul H.sin using 1 <;> first | rfl | simp [point,chartVel] <;> ring

lemma actual_gram(e a τ t:ℝ):
    dot4 (tauVel e a τ t) (tauVel e a τ t)=gam e^2*orb e a t^2 ∧
    dot4 (tauVel e a τ t) (chartVel e a τ t)=0 ∧
    dot4 (chartVel e a τ t) (chartVel e a τ t)=orbD e a t^2+rhoD e a t^2+rho e a t^2*tC e a t^2:=by
  constructor
  · simp [dot4,tauVel,Fin.sum_univ_four]
    linear_combination (orb e a t^2*gam e^2)*(Real.sin_sq_add_cos_sq (gam e*τ))
  constructor
  · simp [dot4,tauVel,chartVel,Fin.sum_univ_four]
    ring
  · simp [dot4,chartVel,Fin.sum_univ_four]
    linear_combination orbD e a t^2*(Real.sin_sq_add_cos_sq (gam e*τ))+
      (rhoD e a t^2+rho e a t^2*tC e a t^2)*(Real.sin_sq_add_cos_sq (internalArc e a t))

lemma sC_pos{e a:ℝ}(V:Valid e a)(t:ℝ):0<sC e a t:=by
  unfold sC
  positivity [gam_pos V,P_pos V,Real.sqrt_pos.2 (q_pos (comp_pos V) t)]

lemma exact_angular_current{e a:ℝ}(V:Valid e a)(t:ℝ):
    rho e a t^2*(tC e a t/sC e a t)=ell e a:=by
  unfold tC sC ell
  field_simp [(rho_pos V t).ne',(gam_pos V).ne',(P_pos V).ne',(Real.sqrt_pos.2 (q_pos (comp_pos V) t)).ne']
  <;>ring

lemma chart_radial_metric{e a:ℝ}(V:Valid e a)(t:ℝ):
    orbD e a t^2+rhoD e a t^2=S e a*Real.sin t^2/rho e a t^2:=by
  have R:=rho_pos V t
  unfold orbD rhoD
  rw [mul_pow,neg_sq,Real.sq_sqrt (S_pos V).le]
  field_simp [R.ne']
  have H:=orb_rho V t
  rw [orb_sq V] at H
  linear_combination S e a*Real.sin t^2*H

lemma true_virasoro_chart{e a:ℝ}(V:Valid e a)(τ t:ℝ):
    dot4 (chartVel e a τ t) (chartVel e a τ t)/(sC e a t)^2+
      dot4 (tauVel e a τ t) (tauVel e a τ t)=1:=by
  have G:=actual_gram e a τ t
  have R:=rho_pos V t
  have H:=sC_pos V t
  have L:rho e a t^2*tC e a t^2/(sC e a t)^2=(ell e a)^2/rho e a t^2:=by
    have J:=congrArg (fun x:ℝ=>x^2) (exact_angular_current V t)
    rw [mul_pow,div_pow] at J
    field_simp [R.ne',H.ne'] at J ⊢
    nlinarith
  have M:(S e a*Real.sin t^2/rho e a t^2)/(sC e a t)^2=rad e a (rho e a t)/rho e a t^2:=by
    rw [rad_factor V,show rho e a t^2-e*a=S e a*Real.sin t^2 by rw [rho_sq V];ring,rho_other V]
    unfold sC
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (q_pos (comp_pos V) t).le]
    field_simp [R.ne',(gam_pos V).ne',(P_pos V).ne',(q_pos (comp_pos V) t).ne']
    <;>ring
  rw [G.1,G.2.2,chart_radial_metric V,add_div,M,L]
  unfold rad
  have J:=orb_rho V t
  field_simp [R.ne']
  linear_combination gam e^2*rho e a t^2*J

lemma arc_endpoints{e a:ℝ}(V:Valid e a):
    spatialArc e a (π/2)=sHalf e a ∧ internalArc e a (π/2)=tHalf e a:=by
  have J:=pull_actual V (sRad e a) (sC e a) (sC_cont V) (fun t T=>pull_s V T)
  exact ⟨J.2.symm,((theta_actual V).2).symm⟩

theorem actual_angular_charge{e a:ℝ}(V:Valid e a):
    lScaled e a=∫t in (0:ℝ)..π/2,gam e*orb e a t^2*sC e a t:=by
  have H:=pull_actual V (lRad e a) (lC e a) (lC_cont V) (fun t T=>pull_l V T)
  unfold lScaled
  rw [H.2]
  apply intervalIntegral.integral_congr
  intro t _
  change lC e a t=gam e*orb e a t^2*sC e a t
  rw [orb_sq V]
  unfold lC sC
  field_simp [(gam_pos V).ne',(P_pos V).ne',(Real.sqrt_pos.2 (q_pos (comp_pos V) t)).ne']
  <;>ring

#print axioms actual_angular_charge
#print axioms point_unit
#print axioms tau_actual
#print axioms chart_actual
#print axioms true_virasoro_chart
end AdS5CFT4.Localization.WilsonFiniteLength
