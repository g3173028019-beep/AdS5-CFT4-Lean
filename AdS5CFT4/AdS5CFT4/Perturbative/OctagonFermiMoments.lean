import AdS5CFT4.Perturbative.BESBoseMoments
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! The genuine real logistic moments in the symmetric off-shell
Davydychev–Usyukina integral. The same Bose periods as BES are
reused, but the Fermi numerator here is just an integration identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Octagon
open Real Set MeasureTheory Filter
open AdS5CFT4.Perturbative.BES (boseMoment bose_eval bose_L1 zeta zetaPos)
open scoped Topology

def logistic(x:ℝ):ℝ:=(1+exp x)⁻¹
def fermiMom(k:ℕ)(x:ℝ):ℝ:=x^k*logistic x

theorem logistic_pos(x:ℝ):0<logistic x:=by unfold logistic;positivity

theorem logistic_cont:Continuous logistic:=by
  unfold logistic
  exact (continuous_const.add continuous_exp).inv₀ (fun x=>by change 1+exp x≠0; positivity)

theorem logistic_flip(x:ℝ):logistic (-x)=1-logistic x:=by
  unfold logistic
  rw [exp_neg]
  field_simp [show exp x≠0 from (exp_pos x).ne']
  <;>ring

theorem logistic_bound(x:ℝ):logistic x≤exp (-x):=by
  unfold logistic
  rw [exp_neg]
  exact inv_anti₀ (exp_pos x) (by linarith)

theorem expMoment(k:ℕ):(∫x in Ioi 0,x^k*exp (-x))=(k.factorial:ℝ):=by
  have H:=integral_rpow_mul_exp_neg_mul_Ioi (a:=(k:ℝ)+1) (r:=1) (by positivity) zero_lt_one
  simp only [add_sub_cancel_right,rpow_natCast,one_div,inv_one,one_rpow,one_mul] at H
  rw [Gamma_nat_eq_factorial] at H
  simpa using H

theorem expMoment_L1(k:ℕ):IntegrableOn (fun x:ℝ=>x^k*exp (-x)) (Ioi 0):=by
  apply Integrable.of_integral_ne_zero
  rw [expMoment]
  positivity

theorem fermiMom_L1(k:ℕ):IntegrableOn (fermiMom k) (Ioi 0):=by
  apply (expMoment_L1 k).mono'
    ((((continuous_id.pow k).mul logistic_cont).aestronglyMeasurable))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
  have P:0<x:=X
  change ‖x^k*logistic x‖≤x^k*exp (-x)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg P.le _) (logistic_pos x).le)]
  exact mul_le_mul_of_nonneg_left (logistic_bound x) (pow_nonneg P.le _)

theorem fermi_bose(k:ℕ)(x:ℝ)(X:0<x):
    fermiMom k x=boseMoment k x-(2/(2:ℝ)^k)*boseMoment k (2*x):=by
  unfold fermiMom logistic boseMoment
  rw [show exp (2*x)=exp x^2 by rw [sq,←exp_add];congr 1;ring,mul_pow]
  have P:1<exp x:=one_lt_exp_iff.mpr X
  rw [show exp x^2-1=(exp x-1)*(exp x+1) by ring]
  field_simp [(sub_pos.mpr P).ne']
  ring

theorem boseDouble_eval(k:ℕ)(K:0<k):
    (∫x in Ioi 0,boseMoment k (2*x))=(k.factorial:ℝ)*zeta (k+1)/2:=by
  rw [integral_comp_mul_left_Ioi (boseMoment k) 0 (by norm_num:0<(2:ℝ)),mul_zero,
    smul_eq_mul,bose_eval k K]
  ring

theorem boseDouble_L1(k:ℕ)(K:0<k):IntegrableOn (fun x:ℝ=>boseMoment k (2*x)) (Ioi 0):=by
  apply Integrable.of_integral_ne_zero
  rw [boseDouble_eval k K]
  exact div_ne_zero (mul_ne_zero (by positivity) (zetaPos (by omega)).ne') (by norm_num)

theorem fermi_eval(k:ℕ)(K:0<k):
    (∫x in Ioi 0,fermiMom k x)=(1-1/(2:ℝ)^k)*(k.factorial:ℝ)*zeta (k+1):=by
  have E:(∫x in Ioi 0,fermiMom k x)=
      ∫x in Ioi 0,boseMoment k x-(2/(2:ℝ)^k)*boseMoment k (2*x):=
    setIntegral_congr_fun measurableSet_Ioi fun x X=>fermi_bose k x X
  rw [E,integral_sub (bose_L1 k K) ((boseDouble_L1 k K).const_mul _),
    integral_const_mul,bose_eval k K,boseDouble_eval k K]
  ring

#print axioms fermi_eval
end AdS5CFT4.Perturbative.Octagon
