import AdS5CFT4.Localization.WilsonBoundaryStrongKernel
/-! Exact physical fold to the source's quarter-circle integral.
The exterior root produces δ√(1+δ²)/(δ²+sin² t) exactly,
so the boundary layer is not an approximated pointwise ansatz. -/
noncomputable section
open Complex Real Filter Set MeasureTheory Metric
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z w zinv)
open SchurGas (circle)
open CuspLaurent (char)

def narrow(d:ℝ)(s:ℝ):ℝ:=d*Real.sqrt (1+d^2)/(d^2+s^2)
def angular(g d t:ℝ):ℝ:=narrow d (Real.sin t)*Real.log (BoundaryFlavor.sinhc (4*π*g*Real.sin t))

lemma Y_delta(g a:ℝ):Y g a=delta g a+Real.sqrt (1+(delta g a)^2):=by
  have H:Real.sqrt (4+(a/(2*g))^2)=2*Real.sqrt (1+(delta g a)^2):=by
    rw [show 4+(a/(2*g))^2=4*(1+(delta g a)^2) by unfold delta;ring,Real.sqrt_mul (by norm_num)]
    norm_num
  unfold Y delta at *
  rw [H]
  ring
lemma Y_minus(g a:ℝ):Y g a^2-1=2*delta g a*Y g a:=by
  rw [Y_delta]
  nlinarith [Real.sq_sqrt (show 0≤1+(delta g a)^2 by positivity)]
lemma Y_plus(g a:ℝ):Y g a^2+1=2*Real.sqrt (1+(delta g a)^2)*Y g a:=by
  rw [Y_delta]
  nlinarith [Real.sq_sqrt (show 0≤1+(delta g a)^2 by positivity)]

lemma delta_pos{g a:ℝ}(G:0<g)(A:0<a):0<delta g a:=by unfold delta;positivity
lemma kernel_narrow{g a:ℝ}(G:0<g)(A:0<a)(t:ℝ):
    foldKernel (Y g a) t=narrow (delta g a) (z t).re:=by
  unfold foldKernel narrow
  rw [show Y g a^4-1=(Y g a^2-1)*(Y g a^2+1) by ring,Y_minus,Y_plus]
  have P:0<Y g a:=Y_pos G A
  have D:0<delta g a:=delta_pos G A
  have B:(2*delta g a*Y g a)^2+4*Y g a^2*(z t).re^2=4*Y g a^2*((delta g a)^2+(z t).re^2):=by ring
  rw [B]
  field_simp [P.ne',(show delta g a^2+(z t).re^2≠0 by positivity)]
  <;> ring

lemma z_re(t:ℝ):(z t).re=Real.cos (2*π*t):=by
  unfold z char
  rw [Complex.exp_re,Complex.mul_re,Complex.mul_im]
  simp <;> ring
lemma w_re(t:ℝ):(w t).re=2*Real.cos (2*π*t):=by
  unfold w
  rw [Complex.add_re,←z_inversion,z_re,z_re]
  rw [show 2*π*(-t)= -(2*π*t) by ring,Real.cos_neg]
  ring
lemma log_angle(g t:ℝ):logReal g t=Real.log (BoundaryFlavor.sinhc (4*π*g*Real.cos (2*π*t))):=by
  unfold logReal
  rw [w_re]
  congr 2
  ring

lemma quadrant_integral(f:ℝ→ℝ)(F:Continuous f)(E:∀x,f (-x)=f x):
    (∫t in (0:ℝ)..2*π,f (Real.cos t))=4*∫t in (0:ℝ)..π/2,f (Real.sin t):=by
  let h:ℝ→ℝ:=fun t=>f (Real.cos t)
  have C:Continuous h:=F.comp Real.continuous_cos
  have Period:Function.Periodic h π:=by
    intro t
    change f (Real.cos (t+π))=f (Real.cos t)
    rw [Real.cos_add_pi,E]
  have I:(∫t in (0:ℝ)..π,h t)=(∫t in π..2*π,h t):=by
    have H:=Period.intervalIntegral_add_eq 0 π
    simpa [two_mul] using H
  have J:(∫t in (0:ℝ)..π/2,h t)=(∫t in π/2..π,h t):=by
    have H:=intervalIntegral.integral_comp_sub_left (f:=h) (a:=0) (b:=π/2) (d:=π)
    have B:∀t,h (π-t)=h t:=by
      intro t
      unfold h
      rw [Real.cos_pi_sub,E]
    simp_rw [B,sub_zero,show π-π/2=π/2 by ring] at H
    exact H
  have K:(∫t in (0:ℝ)..π/2,h t)=∫t in (0:ℝ)..π/2,f (Real.sin t):=by
    have H:=intervalIntegral.integral_comp_sub_left (f:=h) (a:=0) (b:=π/2) (d:=π/2)
    have B:∀t,h (π/2-t)=f (Real.sin t):=by intro t;unfold h;rw [Real.cos_pi_div_two_sub]
    simp_rw [B,sub_self,sub_zero] at H
    exact H.symm
  change (∫t in (0:ℝ)..2*π,h t)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable 0 π) (C.intervalIntegrable π (2*π)),
    ←I,←intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable 0 (π/2)) (C.intervalIntegrable (π/2) π),←J,K]
  ring

theorem exact_quarter{g:ℝ}(G:0<g)(a:ℕ)(A:0<a):
    Real.log (signedF g a)=2/π*∫t in (0:ℝ)..π/2,angular g (delta g a) t:=by
  have A':0<(a:ℝ):=by exact_mod_cast A
  unfold signedF commonF relativeF
  rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),Real.log_exp,Real.log_exp]
  have H:=true_fold g (Y g a) (Y_gt G A')
  rw [mirrorPlus_zero] -- use exact moving exterior root
  have E:(mean g).re+2*(P g (I*(Y g a:ℂ))).re=(2*P g (I*(Y g a:ℂ))+mean g).re:=by rw [Complex.add_re,Complex.mul_re];simp;ring
  rw [E,H]
  unfold circle
  rw [←intervalIntegral.integral_of_le zero_le_one]
  simp_rw [kernel_narrow G A',z_re,log_angle]
  let f:ℝ→ℝ:=fun s=>narrow (delta g a) s*Real.log (BoundaryFlavor.sinhc (4*π*g*s))
  have D:0<delta g a:=delta_pos G A'
  have C:Continuous f:=by
    unfold f narrow
    exact (continuous_const.div ((continuous_const.add (continuous_id.pow 2))) (fun s=>(show 0<delta g a^2+s^2 by positivity).ne')).mul
      ((sinhc_cont.comp (continuous_const.mul continuous_id)).log (fun s=>(BoundaryFlavor.sinhc_pos _).ne'))
  have J:∀s,f (-s)=f s:=by intro s;unfold f narrow;rw [neg_sq,mul_neg,BoundaryFlavor.sinhc_even]
  have K:=intervalIntegral.integral_comp_mul_left (fun t:ℝ=>f (Real.cos t)) (a:=0) (b:=1) (by positivity:2*π≠0)
  simp only [mul_zero,mul_one,smul_eq_mul] at K
  change (∫t in (0:ℝ)..1,f (Real.cos (2*π*t)))=_
  rw [K,quadrant_integral _ C J]
  unfold angular
  change (2*π)⁻¹*(4*∫t in (0:ℝ)..π/2,f (Real.sin t))=2/π*∫t in (0:ℝ)..π/2,f (Real.sin t)
  ring

#print axioms exact_quarter
end AdS5CFT4.Localization.BoundaryDressing
