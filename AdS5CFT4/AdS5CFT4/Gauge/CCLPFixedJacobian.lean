import AdS5CFT4.Gauge.CCLPFixedCharges
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
/-! Actual two-variable unconstrained horizon polynomial derivative.
At the BPS point the radial double root kills the x derivative, but
the fixed-charge spin direction has strictly positive derivative. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPFixed
open Real Filter
open scoped Topology
def dB(a:ℝ):ℝ:=2*a^2*(3-a)*(1+a)^4*(a+2)/(1-a)
def normP(a:ℝ)(z:V):ℝ:=eqP a z/dB a

theorem dB_pos {a:ℝ}(ap:0<a)(au:a<1):0<dB a:=by
  have A:0<3-a:=by linarith
  have B:0<1-a:=by linarith
  unfold dB
  positivity

theorem actual_horizon_jacobian {a:ℝ}(ap:0<a)(au:a<1):
    HasStrictFDerivAt (eqP a) (dB a • ContinuousLinearMap.snd ℝ ℝ ℝ) (x0 a,a):=by
  let z0:V:=(x0 a,a)
  have C (k:ℝ):HasStrictFDerivAt (fun _:V=>k) (0:V→L[ℝ]ℝ) z0:=hasStrictFDerivAt_const (𝕜:=ℝ) k z0
  have A:=hasStrictFDerivAt_fst (𝕜:=ℝ) (p:=z0)
  have B:=hasStrictFDerivAt_snd (𝕜:=ℝ) (p:=z0)
  have Xb:=(C 1).sub (B.pow 2)
  have Qb:=(C (qBar a)).mul (Xb.pow 2)
  have R:=((A.add (B.pow 2)).pow 2).mul ((C 1).add A)
  have D:=(B.mul (((R.add (Qb.pow 2)).add (((C 2).mul (B.pow 2)).mul Qb)).add
      (((A.mul Qb).mul ((C 1).add (B.pow 2)))))).sub
      (((C (jBar a)).mul A).mul (Xb.pow 3))
  change HasStrictFDerivAt (eqP a) _ (x0 a,a) at D
  apply D.congr_fderiv
  apply ContinuousLinearMap.ext
  intro z
  simp [z0,
    qBar,jBar,X,dB,x0]
  field_simp [show 1-a≠0 by linarith]
  ring

theorem normalized_horizon_jacobian {a:ℝ}(ap:0<a)(au:a<1):
    HasStrictFDerivAt (normP a) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x0 a,a):=by
  have D:=(actual_horizon_jacobian ap au).mul_const ((dB a)⁻¹)
  have E:(fun z=>eqP a z*(dB a)⁻¹)=normP a:=by funext z;rw [normP,div_eq_mul_inv]
  rw [show _=normP a from E] at D
  apply D.congr_fderiv
  apply ContinuousLinearMap.ext
  intro z
  simp
  field_simp [(dB_pos ap au).ne']

theorem actual_near_BPS_branch {a:ℝ}(ap:0<a)(au:a<1):
    ∃ b:ℝ→ℝ,b (x0 a)=a ∧ HasDerivAt b 0 (x0 a) ∧
      (∀ᶠ x in 𝓝 (x0 a),0<x ∧ 0<b x ∧ b x<1 ∧
        horizonP (b x) (q a (b x)) (m a (b x)) x=0):=by
  let J:=ContinuousLinearMap.snd ℝ ℝ ℝ
  have D:=normalized_horizon_jacobian ap au
  change HasStrictFDerivAt (normP a) J (x0 a,a) at D
  let R:=ContinuousLinearMap.inr ℝ ℝ ℝ
  have JR:J.comp R=ContinuousLinearMap.id ℝ ℝ:=by ext x;simp [J,R]
  have I:(J.comp R).IsInvertible:=JR ▸ ⟨ContinuousLinearEquiv.refl ℝ ℝ,rfl⟩
  let b:=D.implicitFunctionOfProdDomain I
  have E:=D.eventually_apply_eq_iff_implicitFunctionOfProdDomain I
  have root:b (x0 a)=a:=E.self_of_nhds.mp rfl
  have DJ:=D.hasStrictFDerivAt_implicitFunctionOfProdDomain I
  change HasStrictFDerivAt b (-((J.comp R).inverse ∘L
    (J.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)))) (x0 a) at DJ
  rw [JR,ContinuousLinearMap.inverse_id] at DJ
  have d:HasDerivAt b 0 (x0 a):=by
    apply DJ.hasFDerivAt.hasDerivAt.congr_deriv
    simp [J]
  have T: Tendsto b (𝓝 (x0 a)) (𝓝 a):=D.tendsto_implicitFunctionOfProdDomain I
  have U:Tendsto (fun x:ℝ=>(x,b x)) (𝓝 (x0 a)) (𝓝 (x0 a,a)):=tendsto_id.prodMk_nhds T
  have x0p:0<x0 a:=by unfold x0;positivity
  have P:normP a (x0 a,a)=0:=by unfold normP;rw [actual_base_root ap au,zero_div]
  refine ⟨b,root,d,?_⟩
  filter_upwards [eventually_gt_nhds x0p,T.eventually (lt_mem_nhds ap),T.eventually (gt_mem_nhds au),
    U.eventually E] with x xp bp bu hh
  have E0:=hh.mpr rfl
  rw [P] at E0
  have E1:eqP a (x,b x)=0:=(div_eq_zero_iff.mp E0).resolve_right (dB_pos ap au).ne'
  rw [exact_horizon_bind a x bp] at E1
  exact ⟨xp,bp,bu,(mul_eq_zero.mp E1).resolve_left bp.ne'⟩

#print axioms actual_horizon_jacobian
#print axioms normalized_horizon_jacobian
#print axioms actual_near_BPS_branch
end AdS5CFT4.Gauge.CCLPFixed
