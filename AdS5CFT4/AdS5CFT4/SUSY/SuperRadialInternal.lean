import AdS5CFT4.SUSY.RChannelRootCasimir
import AdS5CFT4.SUSY.ReducedSuperCasimir
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Analytic.Polynomial

/-! Actual inverse internal complex coordinate: α_phys=1/a.
The Bissi–Lukowski internal long block is a weighted true
Legendre harmonic, with eigenvalue 2 C_R under reducedC2.
No second copy of an AdS spacetime mode is introduced. -/
noncomputable section
namespace AdS5CFT4.SUSY.SuperRadial
open Blocks Polynomial Filter
open scoped Topology

def invLeg(n:ℕ)(a:ℂ):ℂ:=(RChannel.leg n).eval a⁻¹
lemma inv_leg_first(n:ℕ){a:ℂ}(ha:a≠0):
 HasDerivAt (invLeg n) (-(RChannel.leg n).derivative.eval a⁻¹/a^2) a:=by
 have D:=((RChannel.leg n).hasDerivAt a⁻¹).comp a (hasDerivAt_inv ha)
 change HasDerivAt ((fun x=>Polynomial.eval x (RChannel.leg n)) ∘ Inv.inv) _ a
 convert D using 1
 simp [div_eq_mul_inv,neg_mul,mul_comm]
lemma inv_leg_jet(n:ℕ){a:ℂ}(ha:a≠0):
 Jet (invLeg n) a (-(RChannel.leg n).derivative.eval a⁻¹/a^2)
 ((RChannel.leg n).derivative.derivative.eval a⁻¹/a^4+
  2*(RChannel.leg n).derivative.eval a⁻¹/a^3):=by
 refine ⟨inv_leg_first n ha,?_,?_⟩
 · have A:=((RChannel.leg n).derivative.hasDerivAt a⁻¹).comp a (hasDerivAt_inv ha)
   have D:=((A.neg).div ((hasDerivAt_id a).pow 2) (pow_ne_zero _ ha))
   have E:HasDerivAt (fun t:ℂ=>-(RChannel.leg n).derivative.eval t⁻¹/t^2)
      ((RChannel.leg n).derivative.derivative.eval a⁻¹/a^4+
       2*(RChannel.leg n).derivative.eval a⁻¹/a^3) a:=by
    convert D using 1
    · funext t;simp [Function.comp_def,Pi.div_apply,Pi.pow_apply,Pi.neg_apply,div_eq_mul_inv,mul_comm]
    · simp [Function.comp_def,Pi.pow_apply,Pi.neg_apply]
      field_simp [ha] <;>ring
   exact E.congr_of_eventuallyEq ((eventually_ne_nhds ha).mono fun t ht=>(inv_leg_first n ht).deriv)
 · exact (eventually_ne_nhds ha).mono (fun t ht=>(inv_leg_first n ht).differentiableAt)
lemma inv_leg_eigen(n:ℕ){a:ℂ}(ha:a≠0):
 SeedAt 0 0 ((n:ℂ)*(n+1)) (invLeg n) a:=by
 have J:=inv_leg_jet n ha
 refine ⟨?_,?_⟩
 · rw [J.first.deriv,J.second.deriv];exact J
 rw [J.first.deriv,J.second.deriv]
 have E:col 0 0 a (invLeg n a) (-(RChannel.leg n).derivative.eval a⁻¹/a^2)
  ((RChannel.leg n).derivative.derivative.eval a⁻¹/a^4+2*(RChannel.leg n).derivative.eval a⁻¹/a^3)
  = - (RChannel.legOp (RChannel.leg n)).eval a⁻¹:=by
  simp only [RChannel.legOp,derivative_mul,derivative_sub,derivative_X,derivative_pow,derivative_X,
   eval_add,eval_mul,eval_sub,eval_X,eval_pow,eval_C,eval_one]
  unfold col
  field_simp [ha]
  norm_num
  field_simp [ha] <;>ring
 rw [E,RChannel.leg_eigen,eval_mul,eval_C]
 unfold invLeg
 ring

def internalWave(n m:ℕ)(a b:ℂ):ℂ:=
 block (invLeg (n+1)) (invLeg m) a b/(a*b)^2
lemma undress_internal(n m:ℕ){a b:ℂ}(ha:a≠0)(hb:b≠0):
 (a*b)^2*internalWave n m a b=block (invLeg (n+1)) (invLeg m) a b:=by
 unfold internalWave
 exact mul_div_cancel₀ _ (pow_ne_zero _ (mul_ne_zero ha hb))
lemma inv_leg_analytic(n:ℕ){a:ℂ}(ha:a≠0):AnalyticAt ℂ (invLeg n) a:=by
 unfold invLeg
 exact (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) (RChannel.leg n) a⁻¹ (Set.mem_univ _)).comp (analyticAt_id.inv ha)
lemma internal_x(n m:ℕ){a b:ℂ}(ha:a≠0)(hb:b≠0)(ab:a≠b):
 AnalyticAt ℂ (fun t=>internalWave n m t b) a:=by
 unfold internalWave
 apply (analytic_block_x ab (inv_leg_analytic _ ha) (inv_leg_analytic _ ha)).div
 · fun_prop
 · exact pow_ne_zero _ (mul_ne_zero ha hb)
lemma internal_y(n m:ℕ){a b:ℂ}(ha:a≠0)(hb:b≠0)(ab:a≠b):
 AnalyticAt ℂ (internalWave n m a) b:=by
 apply (internal_x n m hb ha ab.symm).congr
 exact Eventually.of_forall (fun t=>by simp only [internalWave];rw [symmetric_block (invLeg (n+1)) (invLeg m) a t,mul_comm a t])

theorem internal_polynomial(n m:ℕ){a b:ℂ}(ha:a≠0)(hb:b≠0)(ab:a≠b):
 internalWave n m a b= -(RChannel.harmonic n m).evalEval a⁻¹ b⁻¹/(a*b)^2:=by
 have H:a⁻¹≠b⁻¹:=fun e=>ab (inv_injective e)
 rw [RChannel.harmonic_read n m a⁻¹ b⁻¹ H]
 unfold internalWave block pref alternating invLeg
 field_simp [ha,hb,sub_ne_zero.mpr ab,sub_ne_zero.mpr H]
 ring

theorem internal_eigen(n m:ℕ){a b:ℂ}(ha:a≠0)(hb:b≠0)(ab:a≠b):
 reducedC2 (internalWave n m) a b=
  2*((n:ℂ)*(n+3)+(m:ℂ)*(m+1))*internalWave n m a b:=by
 have E:=twisted_casimir (internalWave n m) ab (internal_x n m ha hb ab) (internal_y n m ha hb ab)
 have GX:(fun t=> (t*b)^2*internalWave n m t b)=ᶠ[𝓝 a](fun t=>block (invLeg (n+1)) (invLeg m) t b):=
  (eventually_ne_nhds ha).mono (fun t ht=>undress_internal n m ht hb)
 have GY:(fun t=> (a*t)^2*internalWave n m a t)=ᶠ[𝓝 b](fun t=>block (invLeg (n+1)) (invLeg m) a t):=
  (eventually_ne_nhds hb).mono (fun t ht=>undress_internal n m ha ht)
 rw [casimir_germ GX GY,compiled_eigenfunction ab (inv_leg_eigen _ ha) (inv_leg_eigen _ hb)
  (inv_leg_eigen _ ha) (inv_leg_eigen _ hb),←undress_internal n m ha hb] at E
 apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero ha hb))
 push_cast at E
 linear_combination -E
#print axioms internal_polynomial
#print axioms internal_eigen
end AdS5CFT4.SUSY.SuperRadial
