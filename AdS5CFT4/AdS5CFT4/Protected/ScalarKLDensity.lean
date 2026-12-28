import AdS5CFT4.Protected.ScalarKLHeat

/-! Positive Källén–Lehmann measure of a separated CFT₄ scalar
primary, arbitrary real Δ>1. The mass-squared density is obtained
by actual two-variable real Gaussian/Schwinger integration and
absolute integrability, not by assigning an imaginary part to a
formally divergent momentum-space expression. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Real
local instance : SFinite posMeasure:=by unfold posMeasure;infer_instance
def rhoFactor(d:ℝ):ℝ:=16*π^2/(4^d*Real.Gamma d*Real.Gamma (d-1))
def density(d μ:ℝ):ℝ:=rhoFactor d*μ^(d-2)
lemma density_pos(d μ:ℝ)(hd:1<d)(hμ:0<μ):0<density d μ:=by
  unfold density rhoFactor
  have g:0<Real.Gamma (d-1):=Gamma_pos_of_pos (by linarith)
  have h:0<Real.Gamma d:=Gamma_pos_of_pos (by linarith)
  positivity
def raw(Q d u μ:ℝ):ℝ:=μ^(d-2)*inverseHeat Q μ u
lemma raw_nonneg(Q d u μ:ℝ)(hμ:0≤μ):0≤raw Q d u μ:=mul_nonneg (Real.rpow_nonneg hμ _) (inverseHeat_nonneg Q μ u)
lemma inner_mass(Q d u:ℝ)(hd:1<d)(hu:0<u):
    (∫ μ:ℝ in Ioi 0,raw Q d u μ)=Real.exp (-(Q/4)*u)*u^(d-1)*Real.Gamma (d-1):=by
  have E(μ:ℝ):raw Q d u μ=Real.exp (-(Q/4)*u)*(μ^((d-1)-1)*Real.exp (-((1/u)*μ))):=by
    unfold raw inverseHeat
    rw [show d-1-1=d-2 by ring,show -μ/u-Q*u/4=(-(Q/4)*u)+(-((1/u)*μ)) by ring,Real.exp_add]
    ring
  simp_rw [E]
  rw [integral_const_mul,Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith:0<d-1) (by positivity:0<1/u)]
  simp [one_div]
  ring
lemma outer_mass(Q d:ℝ)(hQ:0<Q)(hd:1<d):
    (∫u:ℝ in Ioi 0,Real.exp (-(Q/4)*u)*u^(d-1)*Real.Gamma (d-1))=
      (4/Q)^d*Real.Gamma d*Real.Gamma (d-1):=by
  have E(u:ℝ):Real.exp (-(Q/4)*u)*u^(d-1)*Real.Gamma (d-1)=
      Real.Gamma (d-1)*(u^(d-1)*Real.exp (-((Q/4)*u))):=by ring
  simp_rw [E]
  rw [integral_const_mul,Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith:0<d) (by positivity:0<Q/4),show 1/(Q/4)=4/Q by ring]
  ring
theorem true_double_integrable(Q d:ℝ)(hQ:0<Q)(hd:1<d):
    Integrable (Function.uncurry (raw Q d)) (posMeasure.prod posMeasure):=by
  have A:AEStronglyMeasurable (Function.uncurry (raw Q d)) (posMeasure.prod posMeasure):=by
    apply Measurable.aestronglyMeasurable;unfold Function.uncurry raw inverseHeat;fun_prop
  apply (integrable_prod_iff A).2
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with u hu
    have hu0:0<u:=hu
    apply Integrable.of_integral_ne_zero
    change (∫μ:ℝ in Ioi 0,raw Q d u μ)≠0
    rw [inner_mass Q d u hd hu0]
    positivity
  · have K:Integrable (fun u:ℝ=>Real.exp (-(Q/4)*u)*u^(d-1)*Real.Gamma (d-1)) posMeasure:=by
      apply Integrable.of_integral_ne_zero
      change (∫u:ℝ in Ioi 0,Real.exp (-(Q/4)*u)*u^(d-1)*Real.Gamma (d-1))≠0
      rw [outer_mass Q d hQ hd]
      positivity
    refine K.congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with u hu
    have hu0:0<u:=hu
    change _=∫ μ:ℝ in Ioi 0,‖raw Q d u μ‖
    rw [←inner_mass Q d u hd hu0]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with μ hm
    exact (Real.norm_of_nonneg (raw_nonneg Q d u μ hm.le)).symm
theorem exact_double_mass(Q d:ℝ)(hQ:0<Q)(hd:1<d):
    (∫ μ:ℝ in Ioi 0,∫u:ℝ in Ioi 0,raw Q d u μ)=(4/Q)^d*Real.Gamma d*Real.Gamma (d-1):=by
  calc _=∫u:ℝ in Ioi 0,∫μ:ℝ in Ioi 0,raw Q d u μ:=(integral_integral_swap (true_double_integrable Q d hQ hd)).symm
       _=_:=by
         rw [←outer_mass Q d hQ hd]
         apply integral_congr_ae
         filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with u hu
         exact inner_mass Q d u hd hu
/-- True positive spectral representation of Q^−Δ at distinct
Euclidean points, including every Δ>1 and all integer weights.
The massless endpoint Δ=1 would require a delta measure, not this
locally integrable continuum density. -/
theorem separated_KL(Q d:ℝ)(hQ:0<Q)(hd:1<d):
    (∫μ:ℝ in Ioi 0,density d μ*massive Q μ)=Q^(-d):=by
  have E(μ:ℝ):density d μ*massive Q μ=
      (rhoFactor d/(16*π^2))*(∫u:ℝ in Ioi 0,raw Q d u μ):=by
    unfold density massive raw;rw [integral_const_mul];ring
  simp_rw [E]
  rw [integral_const_mul,exact_double_mass Q d hQ hd]
  unfold rhoFactor
  rw [Real.div_rpow (by norm_num:0≤(4:ℝ)) hQ.le,Real.rpow_neg hQ.le]
  have hγ:Real.Gamma d≠0:=(Real.Gamma_pos_of_pos (by linarith)).ne'
  have gγ:Real.Gamma (d-1)≠0:=(Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hγ,gγ,Real.pi_ne_zero,(Real.rpow_pos_of_pos (by norm_num:0<(4:ℝ)) d).ne'] <;>ring
#print axioms true_double_integrable
#print axioms separated_KL
end AdS5CFT4.Protected.ScalarKL
