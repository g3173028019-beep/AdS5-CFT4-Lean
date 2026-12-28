import AdS5CFT4.SUSY.SurfaceNormalBFMode
/-! Selected real Euclidean momentum amplitude and the actual
BF-saturating AdS3 on-shell quadratic boundary action. Its
normalization C=2π T3 L⁴ cosh²u0 follows from the measured
normal-scalar DBI Hessian and circle zero-mode convention.
For lower cutoff z=ε the outward normal gives −C/2 φ z⁻¹φ′.
Use the explicit source scheme log(1/μz), local counterterm
+C/2(φ/z)² and log counterterm −C/2(φ/z)²/log(1/μz).
This is the classical regular-probe generating function per
real momentum mode, with usual on-shell boundary reduction
and W=−S_E input. No quantum determinant. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.SUSY.SurfaceNormal
open AdS5CFT4.Moduli.BFMixed (K0 Kmoment responseCoefficient fluxError
 error_log_product_limit radial_scale_tendsto IR_weighted_moment)
def quadrature(p z:ℝ):ℝ:=
 (deriv (BFwave p) z)^2/z+p^2*BFwave p z^2/z-BFwave p z^2/z^3
theorem actual_boundary_primitive {p z:ℝ}(pp:0<p)(zp:0<z):
 HasDerivAt (fun t=>BFwave p t*BFflux p t) (quadrature p z) z:=by
 have U:=wave_jet pp zp
 have V:=flux_jet pp zp
 have O:=actual_BF_ODE pp zp
 have F:BFflux p z=deriv (BFwave p) z/z:=by
  rw [(wave_jet pp zp).deriv,BFflux]
  field_simp [zp.ne']
 have G:deriv (BFflux p) z=p^2*BFwave p z/z-BFwave p z/z^3:=by
  norm_num [massSq] at O
  field_simp [zp.ne']
  linarith only [O]
 apply (U.fun_mul V).congr_deriv
 rw [←U.deriv,←V.deriv,F,G]
 unfold quadrature
 ring
def uvLog(μ z:ℝ):ℝ:= -log (μ*z)
def bareAction(C a p z:ℝ):ℝ:= -(C/2)*a^2*BFwave p z*BFflux p z
def counterAction(C a p μ z:ℝ):ℝ:=C/2*a^2*(BFwave p z/z)^2*(1-(uvLog μ z)⁻¹)
def renAction(C a p μ z:ℝ):ℝ:=bareAction C a p z+counterAction C a p μ z
lemma exact_read(C a p μ:ℝ){z:ℝ}(zp:0<z)(ln:uvLog μ z≠0):
 renAction C a p μ z=C/2*a^2*(K0 (p*z)*fluxError p z-normalResponse p μ z-(normalResponse p μ z)^2/uvLog μ z):=by
 have K:BFwave p z/z=K0 (p*z):=by unfold BFwave;field_simp [zp.ne']
 have R:normalResponse p μ z=K0 (p*z)-uvLog μ z:=by rw [normalResponse,K,uvLog,sub_neg_eq_add]
 unfold renAction bareAction counterAction
 rw [K,R,BFwave,BFflux,fluxError]
 field_simp [zp.ne',ln] <;>ring
lemma uvLog_atTop {μ:ℝ}(mp:0<μ):Tendsto (uvLog μ) (𝓝[>] 0) atTop:=
 tendsto_neg_atTop_iff.mpr (tendsto_log_nhdsGT_zero.comp (radial_scale_tendsto mp))

theorem actual_renormalized_action(C a:ℝ){p μ:ℝ}(pp:0<p)(mp:0<μ):
 Tendsto (renAction C a p μ) (𝓝[>] 0) (𝓝 (-(C/2)*a^2*responseCoefficient p μ)):=by
 have R:=(actual_BF_read pp mp).2
 have H:=(((error_log_product_limit pp pp).sub R).sub ((R.pow 2).div_atTop (uvLog_atTop mp))).const_mul (C/2*a^2)
 have Z:0-responseCoefficient p μ-0= -responseCoefficient p μ:=by ring
 rw [Z,show C/2*a^2*(-responseCoefficient p μ)= -(C/2)*a^2*responseCoefficient p μ by ring] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin,(uvLog_atTop mp).eventually_gt_atTop (0:ℝ)] with z hz h
 exact (exact_read C a p μ hz h.ne').symm

lemma unweighted_decay(n:ℕ):Tendsto (Kmoment n) atTop (𝓝 0):=by
 have H:=(IR_weighted_moment n).div_atTop tendsto_id
 apply H.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with p pp
 simp only [id_eq]
 field_simp [pp.ne']
theorem regular_IR(C a:ℝ){p:ℝ}(pp:0<p):Tendsto (bareAction C a p) atTop (𝓝 0):=by
 have S:Tendsto (fun z:ℝ=>p*z) atTop atTop:=tendsto_id.const_mul_atTop pp
 have H:=((unweighted_decay 0).comp S)
 have J:=(IR_weighted_moment 1).comp S
 have E:=((H.mul (H.sub J)).const_mul (-(C/2)*a^2))
 simp only [sub_zero,mul_zero] at E
 apply E.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with z zp
 unfold bareAction BFwave BFflux K0
 simp only [Function.comp_apply]
 field_simp [zp.ne'] <;>ring

def generating(C p μ a:ℝ):ℝ:=C/2*a^2*responseCoefficient p μ
theorem actual_generator_first(C p μ a:ℝ):
 HasDerivAt (generating C p μ) (C*a*responseCoefficient p μ) a:=by
 unfold generating
 apply (((hasDerivAt_pow 2 a).const_mul (C/2)).mul_const (responseCoefficient p μ)).congr_deriv
 simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
 ring
theorem actual_generator_second(C p μ a:ℝ):
 HasDerivAt (deriv (generating C p μ)) (C*responseCoefficient p μ) a:=by
 have E:deriv (generating C p μ)=fun t=>C*t*responseCoefficient p μ:=
  funext fun t=>(actual_generator_first C p μ t).deriv
 rw [E]
 simpa using (((hasDerivAt_id' a).const_mul C).mul_const (responseCoefficient p μ))
theorem scheme_independent_difference(C:ℝ){p q μ:ℝ}(pp:0<p)(qp:0<q)(mp:0<μ):
 C*responseCoefficient p μ-C*responseCoefficient q μ=C*log (q/p):=by
 unfold responseCoefficient
 rw [log_div mp.ne' pp.ne',log_div mp.ne' qp.ne',log_div qp.ne' pp.ne']
 ring
def physicalCoeff(T3 L u:ℝ):ℝ:=2*Real.pi*T3*L^4*cosh u^2
theorem flux_normalization(N:ℕ){T3 L:ℝ}(u:ℝ)(dict:T3*L^4=(N:ℝ)/(2*Real.pi^2)):
 physicalCoeff T3 L u=(N:ℝ)*cosh u^2/Real.pi:=by
 unfold physicalCoeff
 calc _=2*Real.pi*(T3*L^4)*cosh u^2:=by ring
      _=_:=by rw [dict];field_simp [Real.pi_ne_zero]
#print axioms actual_boundary_primitive
#print axioms actual_renormalized_action
#print axioms regular_IR
#print axioms actual_generator_second
#print axioms scheme_independent_difference
#print axioms flux_normalization
end AdS5CFT4.SUSY.SurfaceNormal
