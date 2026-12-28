import AdS5CFT4.Perturbative.GiantFTermWeight
import AdS5CFT4.Perturbative.GiantFTermLaplace

/-! Physical source F-term saddle at any fixed regular magnon angle.
T=2πΔ/√λ after combining the winding and leading dressing Boltzmann
factors. The following is the actual local contribution to Eq.(1.5),
not a global contour estimate. The coefficient in Eq.(1.4) is recovered.
No p=π assertion, no quantum µ term or proof of the full S matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantFTerm
open Real Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def localCorrection(c s r T:ℝ):ℝ:=
  -(∫ q:ℝ,localDensity (weight c s) r T q)/(2*Real.pi)

theorem normalized_local_correction(c s r:ℝ)(H:c^2+s^2=1)(S:s<1)(P:0<r)
    (B:∀q:ℝ,|q|≤r→|weight c s q|≤|weight c s 0|+1):
    Tendsto (fun T:ℝ=>sqrt T*exp T*localCorrection c s r T) atTop
      (𝓝 (- (8*(1-c)/(1-s))*sqrt (2*Real.pi)/(2*Real.pi))) :=by
  have L:=actual_gaussian_limit (weight c s) (continuousAt_weight c s S)
    (measurable_weight c s) r (|weight c s 0|+1) P (by positivity) B
  rw [center_weight c s H S] at L
  convert (L.neg.div_const (2*Real.pi)) using 1
  · funext T
    unfold localCorrection
    ring
  · congr 1
    ring

theorem actual_regular_saddle(p:ℝ)(S:sin (p/2)<1):
    ∃r:ℝ,0<r ∧ (∀q:ℝ,|q|≤r→x q≠X (cos (p/2)) (sin (p/2))) ∧
      Tendsto (fun d:ℝ=>sqrt d*exp (2*Real.pi*d)*localCorrection (cos (p/2)) (sin (p/2)) r (2*Real.pi*d))
      atTop (𝓝 (8*sin (p/4)^2/(Real.pi*(sin (p/2)-1)))):=by
  let c:=cos (p/2)
  let s:=sin (p/2)
  have S':s<1:=S
  have H:c^2+s^2=1:=cos_sq_add_sin_sq _
  obtain ⟨r,P,W⟩:=safe_window c s S
  refine ⟨r,P,fun q h=>(W q h).1,?_⟩
  have L:=normalized_local_correction c s r H S P (fun q h=>(W q h).2)
  have Q:Tendsto (fun d:ℝ=>2*Real.pi*d) atTop atTop:=
    (tendsto_const_mul_atTop_of_pos (by positivity :0<2*Real.pi)).2 tendsto_id
  have T:=(L.comp Q).div_const (sqrt (2*Real.pi))
  have E:1-c=2*sin (p/4)^2:=by
    unfold c
    rw [show p/2=2*(p/4) by ring,cos_two_mul]
    nlinarith [sin_sq_add_cos_sq (p/4)]
  have V:(-(8*(1-c)/(1-s))*sqrt (2*Real.pi)/(2*Real.pi))/sqrt (2*Real.pi)=
    8*sin (p/4)^2/(Real.pi*(s-1)):=by
    rw [E]
    field_simp [show Real.pi≠0 by positivity,show 1-s≠0 by linarith,show s-1≠0 by linarith,
      show sqrt (2*Real.pi)≠0 by positivity] <;>ring
  rw [V] at T
  apply T.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with d D
  simp only [Function.comp_apply]
  rw [Real.sqrt_mul (by positivity:0≤2*Real.pi)]
  field_simp [show sqrt (2*Real.pi)≠0 by positivity] <;>ring

#print axioms actual_regular_saddle
end AdS5CFT4.Perturbative.GiantFTerm
