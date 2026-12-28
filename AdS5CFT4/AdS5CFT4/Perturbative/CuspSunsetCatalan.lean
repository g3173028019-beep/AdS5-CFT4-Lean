import Mathlib

/-! Catalan's constant as an independently evaluated real
worldsheet sunset period. The actual logarithmic moments
are changed to positive Gamma integrals by t=e^{-x};
absolute norm summability justifies the geometric-series
integration, rather than treating an endpoint-divergent
formal series as a theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspSunset
open Real Set Filter MeasureTheory
open scoped Topology

def oddRate(n:ℕ):ℝ:=2*(n:ℝ)+1
def catTerm(n:ℕ):ℝ:=(-1:ℝ)^n/(oddRate n)^2
def catalan:ℝ:=∑'n:ℕ,catTerm n
def catDensity(t:ℝ):ℝ:= -log t/(1+t^2)
def logMoment(n:ℕ)(t:ℝ):ℝ:=(-log t)*t^(2*n)
def expCut(x:ℝ):ℝ:=exp (-x)

theorem expCut_image:expCut '' Ioi 0=Ioo (0:ℝ) 1:=by
  ext t;constructor
  · rintro ⟨x,X,rfl⟩;exact ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos X)⟩
  · intro T
    refine ⟨-log t,neg_pos.mpr (log_neg T.1 T.2),?_⟩
    simp [expCut,Real.exp_log T.1]

theorem expCut_jet(x:ℝ):HasDerivAt expCut (-exp (-x)) x:=by
  unfold expCut
  simpa using (hasDerivAt_id x).neg.exp

theorem expCut_inj:InjOn expCut (Ioi (0:ℝ)):=by
  intro x X y Y H
  unfold expCut at H
  exact neg_injective (exp_injective H)

theorem moment_actual(n:ℕ):(∫t in Ioo (0:ℝ) 1,logMoment n t)=1/(oddRate n)^2:=by
  have H:=integral_image_eq_integral_abs_deriv_smul (s:=Ioi (0:ℝ)) (f:=expCut) measurableSet_Ioi
    (fun x _=>(expCut_jet x).hasDerivWithinAt) expCut_inj (logMoment n)
  rw [expCut_image] at H
  rw [H]
  have E(x:ℝ)(X:x∈Ioi 0):abs (-exp (-x)) • logMoment n (expCut x)=
      x*exp (-(oddRate n*x)):=by
    simp only [abs_neg,abs_of_nonneg (exp_pos _).le,smul_eq_mul,logMoment,expCut,log_exp,neg_neg]
    rw [←exp_natCast_mul]
    calc
      _=x*(exp (-x)*exp ((↑(2*n):ℝ)* -x)):=by ring
      _=_:=by rw [←exp_add];unfold oddRate;push_cast;congr 2;ring
  rw [setIntegral_congr_fun measurableSet_Ioi E]
  have V:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=oddRate n)
    (by norm_num) (by unfold oddRate;positivity)
  norm_num [Real.Gamma_nat_eq_factorial] at V
  simpa only [one_div] using V

theorem moment_int(n:ℕ):IntegrableOn (logMoment n) (Ioo 0 1):=by
  apply Integrable.of_integral_ne_zero
  rw [moment_actual]
  unfold oddRate;positivity

theorem signed_packet_actual(n:ℕ):
    (∫t in Ioo (0:ℝ) 1,(-1:ℝ)^n*logMoment n t)=catTerm n:=by
  rw [integral_const_mul,moment_actual,catTerm]
  ring

theorem absolute_packet(n:ℕ):
    (∫t in Ioo (0:ℝ) 1,‖(-1:ℝ)^n*logMoment n t‖)=1/(oddRate n)^2:=by
  rw [←moment_actual]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t T
  have H:0≤logMoment n t:=mul_nonneg (neg_nonneg.mpr (log_nonpos T.1.le T.2.le)) (pow_nonneg T.1.le _)
  dsimp only
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Real.norm_of_nonneg H]

theorem catSeries_summable:Summable (fun n:ℕ=>1/(oddRate n)^2):=by
  have S:Summable (fun n:ℕ=>1/((n:ℝ)+1)^2):=by
    simpa using ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).summable
  apply S.of_nonneg_of_le (fun n=>by unfold oddRate;positivity)
  intro n
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  unfold oddRate;linarith

theorem actual_geometric(t:ℝ)(T:t∈Ioo (0:ℝ) 1):
    HasSum (fun n:ℕ=> (-1:ℝ)^n*logMoment n t) (catDensity t):=by
  have Q:|-(t^2)|<1:=by rw [abs_neg,abs_of_nonneg (sq_nonneg _)];nlinarith [T.1,T.2]
  have H:=(hasSum_geometric_of_abs_lt_one Q).mul_left (-log t)
  have E(n:ℕ):(-log t)*(-(t^2))^n=(-1:ℝ)^n*logMoment n t:=by
    rw [show -(t^2)=(-1:ℝ)*t^2 by ring,mul_pow,←pow_mul]
    unfold logMoment;ring
  simp_rw [E] at H
  simpa [catDensity,div_eq_mul_inv] using H

theorem actual_catalan_integral:(∫t in Ioo (0:ℝ) 1,catDensity t)=catalan:=by
  have I(n:ℕ):IntegrableOn (fun t=>(-1:ℝ)^n*logMoment n t) (Ioo 0 1):=
    (moment_int n).const_mul _
  have S:Summable (fun n:ℕ=>∫t in Ioo (0:ℝ) 1,‖(-1:ℝ)^n*logMoment n t‖):=by
    simp_rw [absolute_packet];exact catSeries_summable
  have H:=hasSum_integral_of_summable_integral_norm I S
  have E:(∫t in Ioo (0:ℝ) 1,∑'n:ℕ,(-1:ℝ)^n*logMoment n t)=∫t in Ioo (0:ℝ) 1,catDensity t:=
    setIntegral_congr_fun measurableSet_Ioo (fun t T=>(actual_geometric t T).tsum_eq)
  rw [E] at H
  simp only [signed_packet_actual] at H
  exact H.tsum_eq.symm

theorem catDensity_int:IntegrableOn catDensity (Ioo 0 1):=by
  have E:logMoment 0=fun t:ℝ=>-log t:=by funext t;simp [logMoment]
  have I:IntegrableOn (fun t:ℝ=>-log t) (Ioo 0 1):=by rw [←E];exact moment_int 0
  apply I.mono' (by
    unfold catDensity
    exact (Real.measurable_log.neg.div (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
  have A:0≤-log t:=neg_nonneg.mpr (log_nonpos T.1.le T.2.le)
  unfold catDensity
  rw [Real.norm_of_nonneg (div_nonneg A (by positivity))]
  exact div_le_self A (by nlinarith [sq_nonneg t])

theorem catalan_positive:0<catalan:=by
  have E:logMoment 0=fun t:ℝ=>-log t:=by funext t;simp [logMoment]
  have J:=moment_int 0
  rw [E] at J
  have I:IntegrableOn (fun t:ℝ=>(-log t)/2) (Ioo 0 1):=J.div_const 2
  have H:(∫t in Ioo (0:ℝ) 1,(-log t)/2)≤∫t in Ioo (0:ℝ) 1,catDensity t:=by
    apply setIntegral_mono_on I catDensity_int measurableSet_Ioo
    intro t T
    have A:0≤-log t:=neg_nonneg.mpr (log_nonpos T.1.le T.2.le)
    unfold catDensity
    apply div_le_div_of_nonneg_left A (by positivity)
    nlinarith [T.1,T.2]
  have E2:(∫t in Ioo (0:ℝ) 1,(-log t)/2)=1/2:=by
    rw [integral_div]
    have J:=moment_actual 0
    norm_num [logMoment,oddRate] at J
    rw [J]
  rw [actual_catalan_integral,E2] at H
  linarith

#print axioms actual_catalan_integral
#print axioms catalan_positive
end AdS5CFT4.Perturbative.CuspSunset
