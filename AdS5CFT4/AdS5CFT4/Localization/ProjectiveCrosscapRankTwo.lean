import AdS5CFT4.Localization.ProjectiveCrosscapOriginal
import AdS5CFT4.Localization.InstantonRadial
/-! The entire untwisted RP^4 partition is absolutely integrable
in the verified weak width domain and genuine finite rank. For U(2), summing
the four actual discrete holonomies simplifies the whole root
sum to −8, not a sum of unsigned lens weights. -/
open MeasureTheory ProbabilityTheory Finset Real
noncomputable section
namespace AdS5CFT4.Localization.ProjectiveCrosscap
open WallRootLimit (rootProd)
theorem root_two {M:Type*}[CommMonoid M](f:Fin 2→Fin 2→M):rootProd f=f 0 1:=by
  unfold rootProd
  simp [Fin.prod_univ_two,prod_filter]
theorem phase_lens_two (a:cartan 2):
    ∑m:Fin 2→Bool,phase m*lens a m=(-8:ℝ):=by
  unfold phase lens
  simp_rw [root_two]
  rw [←Equiv.sum_comp (finTwoArrowEquiv Bool).symm (fun m:Fin 2→Bool↦
    rootSign (m 1) (m 0)*lensRoot (a 1-a 0) (m 1) (m 0))]
  simp [Fintype.sum_prod_type,Fintype.sum_bool,finTwoArrowEquiv,rootSign,lensRoot]
  nlinarith [cosh_sq_sub_sinh_sq (π*(a 1-a 0)/2)]
theorem signed_density_two (σ:ℝ)(a:cartan 2):
    (∑m:Fin 2→Bool,phase m*rawSector σ m a)=
      -8*(exp (-(BoundaryNeumann.halfsq a)/σ^2)*qFactor a):=by
  have E(m:Fin 2→Bool):phase m*rawSector σ m a=
      (exp (-(BoundaryNeumann.halfsq a)/σ^2)*qFactor a)*(phase m*lens a m):=by unfold rawSector;ring
  simp_rw [E,←mul_sum,phase_lens_two]
  ring
theorem actual_rank_two {σ:ℝ}(S:0<σ)(T:σ≤1):
    reducedPartition 2 σ= -(∫a:cartan 2,exp (-(BoundaryNeumann.halfsq a)/σ^2)*qFactor a):=by
  unfold reducedPartition cartanSector
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum _ (fun m _↦(original_weakI S T m).const_mul _)]
  simp_rw [signed_density_two]
  rw [integral_const_mul]
  norm_num
  ring
theorem q_even(d:ℝ):q (-d)=q d:=by
  by_cases D:d=0
  · simp [D]
  · rw [q_at (neg_ne_zero.mpr D),q_at D,mul_neg,sinh_neg,mul_neg,neg_div_neg_eq]
theorem normal_rank_two {σ:ℝ}(S:0<σ)(T:σ≤1):
    reducedPartition 2 σ= -(2*π)*σ^2*(∫z:ℝ,q (σ*z) ∂gaussianReal 0 2):=by
  let f:cartan 2→ℝ:=fun a↦exp (-(BoundaryNeumann.halfsq a)/σ^2)*qFactor a
  have V:=Measure.integral_comp_inv_smul_of_nonneg (volume:Measure (cartan 2)) f (inv_nonneg.mpr S.le)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,inv_inv,smul_eq_mul] at V
  have E(x:cartan 2):f (σ•x)=BoundaryNeumann.gweight x*q (σ*InstantonRadial.gap x):=by
    unfold f BoundaryNeumann.gweight qFactor InstantonRadial.gap
    rw [BoundaryNeumann.halfsq_scale,root_two]
    simp only [Pi.smul_apply,smul_eq_mul,←mul_sub]
    rw [show -(σ^2*BoundaryNeumann.halfsq x)/σ^2=-(BoundaryNeumann.halfsq x) by field_simp [S.ne'],
      show σ*(x 1-x 0)=-(σ*(x 0-x 1)) by ring,q_even]
  simp_rw [E] at V
  rw [BoundaryNeumann.volumeUnit,show BoundaryNeumann.sqrtTwoPi^2=2*π by
    unfold BoundaryNeumann.sqrtTwoPi;rw [sq_sqrt (by positivity)]] at V
  have H:(∫x:cartan 2,q (σ*InstantonRadial.gap x) ∂gaussianCartan 2)=
      ∫z:ℝ,q (σ*z) ∂gaussianReal 0 2:=by
    rw [←InstantonRadial.background]
    exact (integral_map (by unfold InstantonRadial.gap;fun_prop)
      (show AEStronglyMeasurable (fun z:ℝ↦q (σ*z)) _ from (q_cont.comp (by fun_prop)).aestronglyMeasurable)).symm
  rw [H,inv_pow] at V
  rw [actual_rank_two S T]
  change -(∫a:cartan 2,f a)=_
  field_simp [S.ne'] at V ⊢
  linear_combination V
#print axioms normal_rank_two
end AdS5CFT4.Localization.ProjectiveCrosscap
