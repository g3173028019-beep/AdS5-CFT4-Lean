import AdS5CFT4.Perturbative.CuspSunsetCatalan

/-! The actual remaining positive ratio parameter after a
massive bubble and radial integration. For squared masses
(2,1,1), the full ray period is log((1+t)²/(2t))/(1+t²).
The reciprocal and Möbius maps have genuine Jacobians;
the log(1+t) and log 2 pieces cancel exactly, leaving
twice Catalan's absolutely convergent period. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspSunset
open Real Set Filter MeasureTheory
open scoped Topology

def weight(t:ℝ):ℝ:=1/(1+t^2)
def logPlus(t:ℝ):ℝ:=log (1+t)*weight t
def sunsetRay(t:ℝ):ℝ:=log ((1+t)^2/(2*t))*weight t
def reflect(t:ℝ):ℝ:=(1-t)/(1+t)

theorem reflect_image:reflect '' Ioo (0:ℝ) 1=Ioo 0 1:=by
  have R(t:ℝ)(T:t∈Ioo (0:ℝ) 1):reflect t∈Ioo (0:ℝ) 1:=by
    unfold reflect
    have A:0<1+t:=by linarith [T.1]
    exact ⟨div_pos (sub_pos.mpr T.2) A, (div_lt_one A).2 (by linarith [T.1])⟩
  ext t;constructor
  · rintro ⟨x,X,rfl⟩;exact R x X
  · intro T
    refine ⟨reflect t,R t T,?_⟩
    unfold reflect
    have A:0<1+t:=by linarith [T.1]
    field_simp [A.ne']
    <;>ring

theorem reflect_inj:InjOn reflect (Ioo (0:ℝ) 1):=by
  intro x X y Y H
  unfold reflect at H
  have A:0<1+x:=by linarith [X.1]
  have B:0<1+y:=by linarith [Y.1]
  apply (div_eq_div_iff A.ne' B.ne').mp at H
  nlinarith

theorem reflect_jet {t:ℝ}(T:t∈Ioo (0:ℝ) 1):
    HasDerivAt reflect (-2/(1+t)^2) t:=by
  have A:0<1+t:=by linarith [T.1]
  unfold reflect
  convert ((hasDerivAt_id t).const_sub (1:ℝ)).div
    ((hasDerivAt_id t).const_add 1) A.ne' using 1
  · rfl
  · simp only [id];ring

theorem weight_int:IntegrableOn weight (Ioo 0 1):=by
  have C:Continuous weight:=by
    unfold weight
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun t=>by change (1+t^2:ℝ)≠0;positivity)
  exact (C.integrableOn_Icc (a:=0) (b:=1)).mono_set Ioo_subset_Icc_self

theorem logPlus_int:IntegrableOn logPlus (Ioo 0 1):=by
  have C:ContinuousOn (fun t:ℝ=>log (1+t)) (Icc 0 1):=by
    apply Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
    intro t T;exact (by linarith [T.1]:0<1+t).ne'
  have W:Continuous weight:=by
    unfold weight
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun t=>by change (1+t^2:ℝ)≠0;positivity)
  have D:ContinuousOn logPlus (Icc 0 1):=C.mul W.continuousOn
  exact D.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem logplus_reflection(t:ℝ)(T:t∈Ioo (0:ℝ) 1):
    abs (-2/(1+t)^2)*logPlus (reflect t)=log 2*weight t-logPlus t:=by
  have A:0<1+t:=by linarith [T.1]
  have B:0<1+t^2:=by positivity
  unfold logPlus weight reflect
  rw [neg_div,abs_neg,abs_of_nonneg (by positivity:0≤2/(1+t)^2)]
  rw [show 1+(1-t)/(1+t)=2/(1+t) by field_simp [A.ne'];ring,
    Real.log_div (by norm_num) A.ne']
  have H:1+((1-t)/(1+t))^2=2*(1+t^2)/(1+t)^2:=by field_simp [A.ne'];ring
  rw [H]
  field_simp [A.ne',B.ne']
  <;>ring

theorem logplus_half:2*(∫t in Ioo (0:ℝ) 1,logPlus t)=log 2*(∫t in Ioo (0:ℝ) 1,weight t):=by
  have H:=integral_image_eq_integral_abs_deriv_smul (s:=Ioo (0:ℝ) 1) (f:=reflect) measurableSet_Ioo
    (fun t T=>(reflect_jet T).hasDerivWithinAt) reflect_inj logPlus
  rw [reflect_image] at H
  have E(t:ℝ)(T:t∈Ioo 0 1):abs (-2/(1+t)^2) • logPlus (reflect t)=
      log 2*weight t-logPlus t:=logplus_reflection t T
  rw [setIntegral_congr_fun measurableSet_Ioo E,integral_sub (weight_int.const_mul _) logPlus_int,
    integral_const_mul] at H
  linarith only [H]

theorem ray_decomp(t:ℝ)(T:0<t):
    sunsetRay t=2*logPlus t-log 2*weight t+catDensity t:=by
  have A:0<1+t:=by positivity
  unfold sunsetRay logPlus weight catDensity
  rw [Real.log_div (pow_ne_zero 2 A.ne') (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) T.ne']
  push_cast
  ring

theorem ray_half:(∫t in Ioo (0:ℝ) 1,sunsetRay t)=catalan:=by
  rw [setIntegral_congr_fun measurableSet_Ioo (fun t T=>ray_decomp t T.1)]
  have I:IntegrableOn (fun x:ℝ=>2*logPlus x-log 2*weight x) (Ioo 0 1):=
    (logPlus_int.const_mul 2).sub (weight_int.const_mul (log 2))
  have A:(∫t in Ioo (0:ℝ) 1,2*logPlus t-log 2*weight t+catDensity t)=
      (∫t in Ioo (0:ℝ) 1,2*logPlus t-log 2*weight t)+(∫t in Ioo (0:ℝ) 1,catDensity t):=
    integral_add I catDensity_int
  have B:(∫t in Ioo (0:ℝ) 1,2*logPlus t-log 2*weight t)=
      (∫t in Ioo (0:ℝ) 1,2*logPlus t)-(∫t in Ioo (0:ℝ) 1,log 2*weight t):=
    integral_sub (logPlus_int.const_mul 2) (weight_int.const_mul (log 2))
  rw [A,B,integral_const_mul,integral_const_mul,actual_catalan_integral]
  linarith only [logplus_half]

theorem inv_image:(fun t:ℝ=>t⁻¹) '' Ioo 0 1=Ioi 1:=by
  ext t;constructor
  · rintro ⟨x,X,rfl⟩;exact one_lt_inv_iff₀.mpr X
  · intro T
    refine ⟨t⁻¹,⟨inv_pos.mpr (by linarith [show 1<t from T]),inv_lt_one_of_one_lt₀ T⟩,inv_inv t⟩

theorem ray_inv_pull(t:ℝ)(T:0<t):abs (-(t^2)⁻¹)*sunsetRay t⁻¹=sunsetRay t:=by
  have A:0<1+t:=by positivity
  have B:0<1+t^2:=by positivity
  unfold sunsetRay weight
  rw [abs_neg,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  have H:((1+t⁻¹)^2/(2*t⁻¹))=(1+t)^2/(2*t):=by field_simp [T.ne'];ring
  rw [H]
  field_simp [T.ne',B.ne']
  <;>ring

theorem ray_tail:(∫t in Ioi (1:ℝ),sunsetRay t)=catalan:=by
  have J(t:ℝ)(T:t∈Ioo 0 1):HasDerivAt (fun t:ℝ=>t⁻¹) (-(t^2)⁻¹) t:=by
    convert (hasDerivAt_id t).inv T.1.ne' using 1 <;>first | rfl | (simp only [id,inv_pow];ring)
  have H:=integral_image_eq_integral_abs_deriv_smul (s:=Ioo (0:ℝ) 1) (f:=fun t:ℝ=>t⁻¹)
    measurableSet_Ioo
    (fun t T=>(J t T).hasDerivWithinAt)
    (fun x _ y _ E=>inv_injective E) sunsetRay
  rw [inv_image] at H
  rw [H]
  have E(t:ℝ)(T:t∈Ioo 0 1):abs (-(t^2)⁻¹) • sunsetRay t⁻¹=sunsetRay t:=ray_inv_pull t T.1
  rw [setIntegral_congr_fun measurableSet_Ioo E,ray_half]

theorem ray_actual:(∫t in Ioi (0:ℝ),sunsetRay t)=2*catalan:=by
  have A:IntegrableOn sunsetRay (Ioo 0 1):=by apply Integrable.of_integral_ne_zero;rw [ray_half];exact catalan_positive.ne'
  have B:IntegrableOn sunsetRay (Ioi 1):=by apply Integrable.of_integral_ne_zero;rw [ray_tail];exact catalan_positive.ne'
  have C:IntegrableOn sunsetRay (Ioc 0 1):=(integrableOn_Ioc_iff_integrableOn_Ioo).mpr A
  have D:Ioi (0:ℝ)=Ioc 0 1∪Ioi 1:=by
    ext t;simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · intro T;rcases le_or_gt t 1 with H|H
      · exact Or.inl ⟨T,H⟩
      · exact Or.inr H
    · rintro (H|H)
      · exact H.1
      · linarith
  rw [D,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi C B,
    integral_Ioc_eq_integral_Ioo,ray_half,ray_tail]
  ring

#print axioms logplus_half
#print axioms ray_actual
end AdS5CFT4.Perturbative.CuspSunset
