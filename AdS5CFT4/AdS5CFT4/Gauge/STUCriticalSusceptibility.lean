import AdS5CFT4.Gauge.STUCriticalThermo
/-! Actual fixed-temperature susceptibility of the planar single-charge
STU thermal branch. The critical coordinate is x=√2, not a fitted
critical exponent. Calculate the real derivatives and normalized
critical limits from the independently measured thermodynamic map. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real Filter Set
open scoped Topology
def densityScale(G T:ℝ):ℝ:=π^2*T^3/G
def rhoShape(x:ℝ):ℝ:=x*(1+x^2)^2/(2+x^2)^3
def rhoShapeD(x:ℝ):ℝ:= (1+x^2)*(2+5*x^2-x^4)/(2+x^2)^4
def susceptibility(G T x:ℝ):ℝ:=deriv (fixedT_rho G T) x/deriv (fixedT_mu T) x
theorem fixedT_density_formula(G T x:ℝ):fixedT_rho G T x=densityScale G T*rhoShape x:=by
  have R:root x^2=1+x^2:=sq_sqrt (by positivity)
  unfold fixedT_rho rho fixedT_h densityScale rhoShape
  by_cases H:G=0
  · simp [H]
  · field_simp [H,pi_ne_zero,show 2+x^2≠0 by positivity]
    ring_nf
    rw [show root x^4=(root x^2)^2 by ring,R]
    ring
theorem actual_shape_derivative(x:ℝ):HasDerivAt rhoShape (rhoShapeD x) x:=by
  have U:HasDerivAt (fun z:ℝ=>z*(1+z^2)^2) ((1+x^2)^2+x*2*(1+x^2)*(2*x)) x:=by
    convert (hasDerivAt_id' x).fun_mul (((hasDerivAt_pow 2 x).const_add 1).fun_pow 2) using 1
    norm_num
    ring
  have V:HasDerivAt (fun z:ℝ=>(2+z^2)^3) (3*(2+x^2)^2*(2*x)) x:=by
    convert ((hasDerivAt_pow 2 x).const_add 2).fun_pow 3 using 1
    norm_num
  unfold rhoShape rhoShapeD
  apply (U.div V (by positivity)).congr_deriv
  field_simp [show 2+x^2≠0 by positivity]
  <;>ring
theorem actual_fixedT_rho_jet(G T x:ℝ):HasDerivAt (fixedT_rho G T) (densityScale G T*rhoShapeD x) x:=by
  rw [show fixedT_rho G T=(fun x=>densityScale G T*rhoShape x) from funext (fixedT_density_formula G T)]
  exact (actual_shape_derivative x).const_mul _
theorem actual_fixedT_mu_jet {T:ℝ}(tp:0<T)(x:ℝ):
    HasDerivAt (fixedT_mu T) (T*(2*π*(2-x^2)/(2+x^2)^2)) x:=by
  rw [show fixedT_mu T=(fun x=>T*beta x) from funext (fun x=>(actual_fixed_temperature tp x).2.2)]
  exact (actual_beta_derivative x).const_mul T
theorem actual_scaled_susceptibility {G T x:ℝ}(tp:0<T)(xp:0<x)(xu:x<criticalX):
    (2-x^2)*susceptibility G T x=densityScale G T*rhoShapeD x*(2+x^2)^2/(2*π*T):=by
  have X:0<2-x^2:=by unfold criticalX at xu;nlinarith [sq_sqrt (by norm_num:0≤(2:ℝ)),mul_pos (sub_pos.mpr xu) (show 0<x+sqrt 2 by positivity)]
  unfold susceptibility
  rw [(actual_fixedT_rho_jet G T x).deriv,(actual_fixedT_mu_jet tp x).deriv]
  field_simp [X.ne',tp.ne',pi_ne_zero,show 2+x^2≠0 by positivity]
  <;>ring
theorem actual_susceptibility_critical {G T:ℝ}(gp:0<G)(tp:0<T):
    Tendsto (fun x=>(2-x^2)*susceptibility G T x) (𝓝[<] criticalX) (𝓝 (3*π*T^2/(4*G))):=by
  let C:=fun x:ℝ=>densityScale G T*rhoShapeD x*(2+x^2)^2/(2*π*T)
  have H:ContinuousAt C criticalX:=by unfold C rhoShapeD;fun_prop (disch:=positivity)
  have E:C criticalX=3*π*T^2/(4*G):=by
    unfold C rhoShapeD criticalX densityScale
    rw [sq_sqrt (by norm_num:0≤(2:ℝ)),show sqrt 2^4=(sqrt 2^2)^2 by ring,sq_sqrt (by norm_num:0≤(2:ℝ))]
    field_simp [tp.ne',gp.ne',pi_ne_zero]
    <;>ring
  have T0:=H.tendsto.mono_left (show 𝓝[<] criticalX≤𝓝 criticalX from nhdsWithin_le_nhds)
  rw [E] at T0
  apply T0.congr'
  have P:∀ᶠ x in 𝓝[<] criticalX,0<x:=nhdsWithin_le_nhds (Ioi_mem_nhds (show 0<criticalX by unfold criticalX;positivity))
  filter_upwards [self_mem_nhdsWithin,P] with x xu xp
  exact (actual_scaled_susceptibility (G:=G) tp xp xu).symm
theorem beta_distance_factor {x:ℝ}(xp:0<x)(xu:x<criticalX):
    criticalBeta-beta x=π^2*(2-x^2)^2/(2*(2+x^2)^2*(criticalBeta+beta x)):=by
  have B:0<beta x:=by unfold beta;positivity
  have C:0<criticalBeta:=by unfold criticalBeta;positivity
  have H:=critical_relation x
  field_simp [show 2+x^2≠0 by positivity,show criticalBeta+beta x≠0 by positivity] at H ⊢
  linear_combination H
theorem actual_sqrt_distance {x:ℝ}(xp:0<x)(xu:x<criticalX):
    sqrt (criticalBeta-beta x)/(2-x^2)=
      π/sqrt (2*(2+x^2)^2*(criticalBeta+beta x)):=by
  have X:0<2-x^2:=by unfold criticalX at xu;nlinarith [sq_sqrt (by norm_num:0≤(2:ℝ)),mul_pos (sub_pos.mpr xu) (show 0<x+sqrt 2 by positivity)]
  have B:0<beta x:=by unfold beta;positivity
  have C:0<criticalBeta:=by unfold criticalBeta;positivity
  rw [beta_distance_factor xp xu,Real.sqrt_div (by positivity),sqrt_mul (sq_nonneg _),sqrt_sq pi_pos.le,sqrt_sq X.le]
  field_simp [X.ne',sqrt_ne_zero'.mpr (by positivity)]
#print axioms actual_susceptibility_critical
#print axioms actual_sqrt_distance
end AdS5CFT4.Gauge.STUCritical
