import AdS5CFT4.Moduli.D3EllipsoidSourceLimit
import AdS5CFT4.Moduli.D3EllipsoidIIB
/-! Compare the actual bounded-source Green asymptotics to the
independent six-axis IIB metric along all true Cartesian axes.
A positive measure confined to the five-axis ellipsoid cannot
generate this normalized exterior field, even if tested only
along the six axes. No all-source uniqueness or quantum claim. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Filter Set Finset MeasureTheory
open scoped BigOperators Topology
def axisUnit (i:Fin 6):R6:=fun j=>if j=i then 1 else 0
theorem axisUnit_unit (i:Fin 6):Unit (axisUnit i):=by
  unfold Unit axisUnit
  simp [ite_pow,Finset.sum_ite_eq']
theorem axisUnit_angle (a:R6)(i:Fin 6):avgAngle a (axisUnit i)=a i:=by
  unfold avgAngle axisUnit
  simp [ite_pow, mul_ite,Finset.sum_ite_eq']
def farParam (a:R6)(i:Fin 6)(v:ℝ):ℝ:=v/(1+a i*v)
def chartFarRatio (L:ℝ)(a:R6)(i:Fin 6)(v:ℝ):ℝ:=
    let r:ℝ:=1/sqrt v
    let u:=axisUnit i
    let y:D3Transverse:=WithLp.toLp 2 (coord a r u)
    (∑k:Fin 6,(y k)^2)^2*Hcart L a y/L^4
/-- Literal exterior comparisons along opposite Cartesian axes;
integratedEven is the normalized even pair of ordinary D3
Green kernels, with farParam equal to inverse true radius². -/
def actual_far_source_eq (L:ℝ)(a:R6)(μ:Measure R6):Prop:=
    ∀i:Fin 6,∀ᶠ v in 𝓝[>] (0:ℝ),
      integratedEven μ i (farParam a i v)=chartFarRatio L a i v
theorem chartFar_actual (L:ℝ)(lp:0<L){a:R6}(an:∀i,0≤a i)(i:Fin 6){v:ℝ}(vp:0<v):
    chartFarRatio L a i v=physicalMonopoleRatio a (axisUnit i) v:=by
  have r:0<1/sqrt v:=by positivity
  have q:((1/sqrt v)^2)⁻¹=v:=by rw [div_pow,sq_sqrt vp.le,one_pow];field_simp
  unfold chartFarRatio
  dsimp only
  change (∑k:Fin 6,(coord a (1/sqrt v) (axisUnit i) k)^2)^2*
    Hcart L a (WithLp.toLp 2 (coord a (1/sqrt v) (axisUnit i)))/L^4=_
  rw [Hcart_original_chart lp an r (axisUnit_unit i),actual_monopole_ratio lp an r (axisUnit_unit i),q]
theorem far_param_is_cart_radius {a:R6}(an:∀i,0≤a i)(i:Fin 6){v:ℝ}(vp:0<v):
    farParam a i v=(∑k:Fin 6,(coord a (1/sqrt v) (axisUnit i) k)^2)⁻¹:=by
  have rp:0<1/sqrt v:=by positivity
  have e(k:Fin 6):(coord a (1/sqrt v) (axisUnit i) k)^2=
      if k=i then 1/v+a i else 0:=by
    unfold coord axisUnit axis
    split_ifs with h
    · subst k;rw [mul_one,sq_sqrt (by positivity [an i] :0≤(1/sqrt v)^2+a i),div_pow,sq_sqrt vp.le,one_pow]
    · simp
  rw [show (∑k:Fin 6,(coord a (1/sqrt v) (axisUnit i) k)^2)=1/v+a i by
      simp_rw [e]
      simp]
  unfold farParam
  have h:0<1+a i*v:=by positivity [an i]
  have h2:0<1/v+a i:=by positivity [an i]
  field_simp [vp.ne',h.ne',h2.ne']<;>ring
theorem far_param_limit {a:R6}(an:∀i,0≤a i)(i:Fin 6):
    Tendsto (farParam a i) (𝓝[>]0) (𝓝[>]0):=by
  have C:ContinuousAt (farParam a i) 0:=by unfold farParam;fun_prop (disch:=norm_num)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa [farParam] using C.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with v vp
    unfold farParam
    exact div_pos (show 0<v from vp) (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (an i) (show 0<v from vp).le))
theorem chartFar_rate (a:R6)(i:Fin 6):
    Tendsto (fun v=>(physicalMonopoleRatio a (axisUnit i) v-1)/v)
      (𝓝[>]0) (𝓝 (3*(a i-avg a))):=by
  have h:=true_cartesian_ratio_jet a (axisUnit i) (axisUnit_unit i)
  rw [axisUnit_angle] at h
  have H:=h.tendsto_slope_zero_right
  simpa [physicalMonopoleRatio,logQ0,delta0_zero a (axisUnit i) (axisUnit_unit i),div_eq_mul_inv,mul_comm] using H
theorem actual_far_match_quad {L:ℝ}(lp:0<L){a:R6}(an:∀i,0≤a i)
    {μ:Measure R6}[IsProbabilityMeasure μ]{C:ℝ}(Cp:0<C)
    (bounded:∀ᵐ x ∂μ,cartSq x≤C)(source:actual_far_source_eq L a μ)(i:Fin 6):
    quadRead μ i=3*(a i-avg a):=by
  have J:=(actual_source_quadrupole Cp bounded i).comp (far_param_limit an i)
  have k:ContinuousAt (fun v:ℝ=>(1+a i*v)⁻¹) 0:=by fun_prop (disch:=norm_num)
  have K:Tendsto (fun v:ℝ=>(1+a i*v)⁻¹) (𝓝[>]0) (𝓝 1):=by
    simpa using k.tendsto.mono_left nhdsWithin_le_nhds
  have h:=J.mul K
  rw [mul_one] at h
  have E:Tendsto (fun v=>(physicalMonopoleRatio a (axisUnit i) v-1)/v) (𝓝[>]0) (𝓝 (quadRead μ i)):=by
    apply h.congr'
    filter_upwards [source i,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with v hs vp
    have vpos:0<v:=vp
    have P:0<1+a i*v:=by positivity [an i]
    simp only [Function.comp_apply]
    rw [hs,chartFar_actual L lp an i vpos]
    unfold farParam
    field_simp [vpos.ne',P.ne',show 1+v*a i≠0 by simpa [mul_comm] using P.ne']
  exact tendsto_nhds_unique E (chartFar_rate a i)
theorem no_positive_confocal_five_axis_source {L:ℝ}(lp:0<L){a:R6}{j:Fin 6}
    (az:a j=0)(ap:∀i,i≠j→0<a i){μ:Measure R6}[IsProbabilityMeasure μ]
    (cap:∀ᵐ x ∂μ,Cap a j x)(source:actual_far_source_eq L a μ):False:=by
  have an(i:Fin 6):0≤a i:=by
    by_cases h:i=j
    · subst i;rw [az]
    · exact (ap i h).le
  let C:ℝ:=1+∑i:Fin 6,a i
  have Cp:0<C:=by
    dsimp [C]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg (fun i _=>an i))
  have bound:∀ᵐ x ∂μ,cartSq x≤C:=cap.mono (fun x hx=>(cartSq_bound az ap hx).trans (by dsimp [C];linarith))
  apply no_positive_five_axis_source az ap cap
  intro i
  exact actual_far_match_quad lp an Cp bound source i
#print axioms far_param_is_cart_radius
#print axioms actual_far_match_quad
#print axioms no_positive_confocal_five_axis_source
end AdS5CFT4.Moduli.Ellipsoid
