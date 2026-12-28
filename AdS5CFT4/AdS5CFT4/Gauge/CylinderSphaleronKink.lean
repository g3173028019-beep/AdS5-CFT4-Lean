import AdS5CFT4.Gauge.CylinderSphaleronTopology
/-! Real Euclidean selfdual cylinder interpolation between the
two flat pure-gauge endpoints. Actual first-order solution,
measured finite-interval action and improper total topological
charge. No claim of the semiclassical rate/determinant. -/
noncomputable section
namespace AdS5CFT4.Gauge.CylinderSphaleron
open Real Complex Filter Set MeasureTheory
open scoped Topology Interval
def kink(R t0 t:ℝ):ℝ:=(1+Real.exp (-2*(t-t0)/R))⁻¹
def kinkD(R t0 t:ℝ):ℝ:=2/R*kink R t0 t*(1-kink R t0 t)
theorem kink_range(R t0 t:ℝ):0<kink R t0 t∧kink R t0 t<1:=by
  unfold kink
  exact ⟨inv_pos.mpr (by positivity),inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-2*(t-t0)/R)])⟩
theorem kink_jet(R t0 t:ℝ):HasDerivAt (kink R t0) (kinkD R t0 t) t:=by
  have F:=(((((hasDerivAt_id' t).sub_const t0).const_mul (-2)).div_const R).exp.const_add 1)
  apply ((F.inv (by positivity)).congr_deriv)
  unfold kinkD kink
  field_simp [show 1+Real.exp (-2*(t-t0)/R)≠0 by positivity] <;>ring
theorem actual_selfdual {R:ℝ}(hr:R≠0)(t0 t:ℝ)(i:Fin 3):
    E R (kinkD R t0 t) i=B R (kink R t0 t) i:=by
  rw [magnetic_read R _ hr]
  unfold E X kinkD
  push_cast
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr hr]
  ring
theorem kink_low {R:ℝ}(hr:0<R)(t0:ℝ):Tendsto (kink R t0) atBot (𝓝 0):=by
  have E:Tendsto (fun t:ℝ=>-2*(t-t0)/R) atBot atTop:=by
    have A:Tendsto (fun t:ℝ=>t-t0) atBot atBot:=by
      simpa only [sub_eq_add_neg,id_eq] using tendsto_atBot_add_const_right atBot (-t0) tendsto_id
    have B:=A.const_mul_atBot_of_neg (by norm_num:(-2:ℝ)<0)
    exact B.atTop_div_const hr
  have J:=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atBot 1 (Real.tendsto_exp_atTop.comp E))
  exact J
theorem kink_high {R:ℝ}(hr:0<R)(t0:ℝ):Tendsto (kink R t0) atTop (𝓝 1):=by
  have A:Tendsto (fun t:ℝ=>t-t0) atTop atTop:=by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-t0) tendsto_id
  have B:=A.const_mul_atTop_of_neg (by norm_num:(-2:ℝ)<0)
  have E:=Real.tendsto_exp_atBot.comp (B.atBot_div_const hr)
  have J:=(E.const_add 1).inv₀ (by norm_num:(1:ℝ)+0≠0)
  change Tendsto (fun t:ℝ=>(1+Real.exp (-2*(t-t0)/R))⁻¹) atTop (𝓝 1)
  convert J using 1 <;>norm_num
theorem euclidean_completion(R g f v:ℝ)(hr:R≠0)(hg:g≠0):
    energy R g f v=inertia R g*(v-2/R*f*(1-f))^2+
       (8*π^2/g^2)*pontryaginRate R f v:=by
  rw [(actual_action R g f v hr hg).2,pontryagin_read R f v hr]
  unfold inertia potential
  field_simp [hr,hg] <;>ring
theorem topological_primitive {R g:ℝ}(hr:R≠0)(hg:g≠0)(t0 t:ℝ):
    HasDerivAt (fun t=>(8*π^2/g^2)*actualCS R (kink R t0 t))
      (energy R g (kink R t0 t) (kinkD R t0 t)) t:=by
  apply ((actual_CS_jet (kink_jet R t0 t) hr).const_mul (8*π^2/g^2)).congr_deriv
  rw [euclidean_completion R g _ _ hr hg,kinkD,sub_self,zero_pow (by norm_num),mul_zero,zero_add]
theorem actual_finite_action {R g:ℝ}(hr:0<R)(hg:g≠0)(t0 a b:ℝ):
    (∫t in a..b,energy R g (kink R t0 t) (kinkD R t0 t))=
     (8*π^2/g^2)*(Ncs (kink R t0 b)-Ncs (kink R t0 a)):=by
  have C:Continuous (fun t=>energy R g (kink R t0 t) (kinkD R t0 t)):=by
    simp_rw [(actual_action R g _ _ hr.ne' hg).2]
    unfold inertia potential kinkD kink
    fun_prop (disch:=first | positivity | intro x; positivity)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _=>topological_primitive hr.ne' hg t0 t) (C.intervalIntegrable a b)
  rw [H,cs_read R _ hr.ne',cs_read R _ hr.ne']
  ring
theorem actual_total_action {R g:ℝ}(hr:0<R)(hg:g≠0)(t0:ℝ):
    Tendsto (fun T=>∫t in (-T)..T,energy R g (kink R t0 t) (kinkD R t0 t))
      atTop (𝓝 (8*π^2/g^2)):=by
  have C:Continuous Ncs:=by unfold Ncs;fun_prop
  have A:=C.continuousAt.tendsto.comp (kink_high hr t0)
  have B:=C.continuousAt.tendsto.comp ((kink_low hr t0).comp tendsto_neg_atTop_atBot)
  have H:=(A.sub B).const_mul (8*π^2/g^2)
  norm_num [Ncs] at H
  apply H.congr
  intro T
  exact (actual_finite_action hr hg t0 (-T) T).symm
#print axioms kink_jet
#print axioms actual_selfdual
#print axioms actual_finite_action
#print axioms actual_total_action
end AdS5CFT4.Gauge.CylinderSphaleron
