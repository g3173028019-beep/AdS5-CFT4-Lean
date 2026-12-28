import AdS5CFT4.Perturbative.O6ArbitraryCutoffOperator

/-! Exact continuous O(6) maximum-charge density at arbitrary finite
positive rapidity cutoff B, from the source integral equation and
measured kernel. Its positivity is deduced from the actual equation
at the compact-domain minimum. The strong SYM FRS relation and mass
parameter remain external physical inputs. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Dilute
open Real Set MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
local instance finiteDomainDensity:IsFiniteMeasure (volume:Measure Domain):=
  ⟨by rw [real_domain_volume];norm_num⟩

def densityUnit {B:ℝ}(P:0<B):Lˣ:=Units.oneSub (op B) (all_cutoff_contraction P)
def densityAll(m:ℝ){B:ℝ}(P:0<B):H:=(((densityUnit P)⁻¹:Lˣ):L) (drive m B)

theorem density_eq(m:ℝ){B:ℝ}(P:0<B):
    densityAll m P=drive m B+op B (densityAll m P):=by
  have E:(1-op B)*(((densityUnit P)⁻¹:Lˣ):L)=1:=by
    have J:(densityUnit P:L)=1-op B:=by unfold densityUnit;rw [Units.val_oneSub]
    rw [←J];exact (densityUnit P).mul_inv
  have T:=congrArg (fun f:L=>f (drive m B)) E
  simp only [mul_apply_eq_comp,sub_apply,one_apply_eq_self] at T
  change densityAll m P-op B (densityAll m P)=drive m B at T
  exact sub_eq_iff_eq_add.mp T

theorem density_actual(m:ℝ){B:ℝ}(P:0<B)(x:Domain):
    densityAll m P x=m*cosh (B*(x:ℝ))+
      B*∫y:Domain,kernel (B*((x:ℝ)-(y:ℝ)))*densityAll m P y:=by
  have E:=congrArg (fun f:H=>f x) (density_eq m P)
  simpa only [ContinuousMap.add_apply,op_eval,applyKernel,drive,ContinuousMap.coe_mk] using E

theorem density_unique(m:ℝ){B:ℝ}(P:0<B)(f:H)(F:f=drive m B+op B f):
    f=densityAll m P:=by
  have E:=density_eq m P
  have D:f-densityAll m P=op B (f-densityAll m P):=by
    rw [map_sub]
    nth_rw 1 [F,E]
    abel
  have N:‖f-densityAll m P‖≤ intervalMass B*‖f-densityAll m P‖:=by
    calc _=‖op B (f-densityAll m P)‖:=congrArg norm D
         _≤_:=exact_operator_bound P _
  have Z:‖f-densityAll m P‖=0:=by
    by_contra C
    have V:0<‖f-densityAll m P‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm C)
    linarith [mul_lt_mul_of_pos_right (intervalMass_lt_one B) V]
  exact sub_eq_zero.mp (norm_eq_zero.mp Z)

theorem density_pointwise_unique(m:ℝ){B:ℝ}(P:0<B)(f:H)
    (E:∀x:Domain,f x=m*cosh (B*(x:ℝ))+B*∫y:Domain,kernel (B*((x:ℝ)-(y:ℝ)))*f y):
    f=densityAll m P:=by
  apply density_unique m P
  ext x
  change f x=drive m B x+(op B) f x
  rw [op_eval]
  exact E x

theorem density_nonnegative {m B:ℝ}(M:0 < m)(P:0<B)(x:Domain):0≤ densityAll m P x:=by
  let f:=densityAll m P
  have H:∃a:Domain,∀y:Domain,f a≤ f y:=by
    have U:(univ:Set Domain).Nonempty:=⟨⟨0,by constructor <;>norm_num⟩,mem_univ _⟩
    obtain ⟨a,_,A⟩:=isCompact_univ.exists_isMinOn U f.continuous.continuousOn
    exact ⟨a,fun y=>A (mem_univ y)⟩
  obtain ⟨a,A⟩:=H
  change 0≤ f x
  suffices HA:0≤ f a from HA.trans (A x)
  by_contra N
  have NA:f a<0:=lt_of_not_ge N
  have E:=density_actual m P a
  change f a=m*cosh (B*(a:ℝ))+B*∫y:Domain,kernel (B*((a:ℝ)-(y:ℝ)))*f y at E
  have I:(∫y:Domain,kernel (B*((a:ℝ)-(y:ℝ)))*f a)≤
      ∫y:Domain,kernel (B*((a:ℝ)-(y:ℝ)))*f y:=by
    apply integral_mono ((row_weight_L1 B a).mul_const _) (integrand_L1 B f a)
    intro y
    exact mul_le_mul_of_nonneg_left (A y) (physical_kernel_positive _).le
  rw [integral_mul_const] at I
  have L:=mul_le_mul_of_nonneg_left I P.le
  rw [←mul_assoc] at L
  have K:=mul_le_mul_of_nonpos_right (row_mass_bound P a) NA.le
  have C:=mul_pos M (cosh_pos (B*(a:ℝ)))
  have R:=mul_lt_mul_of_neg_right (intervalMass_lt_one B) NA
  linarith

theorem density_lower_bound {m B:ℝ}(M:0 < m)(P:0<B)(x:Domain):
    m*cosh (B*(x:ℝ))≤ densityAll m P x:=by
  rw [density_actual]
  apply le_add_of_nonneg_right
  apply mul_nonneg P.le
  apply integral_nonneg
  intro y
  exact mul_nonneg (physical_kernel_positive _).le (density_nonnegative M P y)

theorem density_strict_positive {m B:ℝ}(M:0 < m)(P:0<B)(x:Domain):0< densityAll m P x:=
  (mul_pos M (cosh_pos _)).trans_le (density_lower_bound M P x)

#print axioms density_actual
#print axioms density_pointwise_unique
#print axioms density_strict_positive
end AdS5CFT4.Perturbative.O6Dilute
