import AdS5CFT4.SUSY.MassFourthJets

/-! # A single global Gaussian majorant for the last two mass derivatives
The constants may depend on the fixed rank and fixed coupling, but not
on mass in [-1,1] or on an eigenvalue cutoff. -/
open Real Set Filter Finset MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.SphereFourth
open Localization Localization.MassKernel Localization.MassAction Localization.MassCurvature Localization.MassEnvelope Localization.MassHessian Localization.MassLinear

def A {N}(s:ℝ)(x:cartan N):=(1+bound N)*exp (E s x)
def major {N}(s:ℝ)(x:cartan N):=15*(A s x)^5

theorem a_one {N}(s:ℝ)(x:cartan N):1≤A s x := by
  have P:1≤exp (E s x):=by simpa only [←exp_zero] using exp_le_exp.mpr (E_pos s x).le
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (bound_nn N)) P

theorem all_cap {N}(s:ℝ)(x:cartan N){m:ℝ}(hm:m∈Icc (-1:ℝ) 1) :
    |F s m x|≤A s x ∧ |L1 s x m|≤A s x ∧ |L2 s x m|≤A s x ∧
    |L3 s x m|≤A s x ∧ |L4 s x m|≤A s x := by
  have E1:1≤exp (E s x):=by simpa using exp_le_exp.mpr (E_pos s x).le
  have AE:exp (E s x)≤A s x:=le_mul_of_one_le_left (exp_pos _).le (le_add_of_nonneg_right (bound_nn N))
  have B:bound N≤A s x:=by unfold A;have H:=mul_le_mul_of_nonneg_left E1 (by linarith [bound_nn N]:0≤1+bound N);linarith
  have E':E s x≤A s x:= (by linarith [add_one_le_exp (E s x)] : E s x≤exp (E s x)).trans AE
  refine ⟨?_,(MassEnvelope.bound1 s x hm).trans E',(MassEnvelope.bound2 s x hm).trans E',
    (three_bound s x hm).trans B,(four_bound s x m).trans B⟩
  unfold F;rw [abs_of_pos (exp_pos _)];exact (exp_le_exp.mpr ((le_abs_self _).trans (bound0 s x hm))).trans AE

theorem moments_bound {N}(s:ℝ)(x:cartan N){m:ℝ}(hm:m∈Icc (-1:ℝ) 1) :
    ‖F3 s m x‖≤major s x ∧ ‖F4 s m x‖≤major s x := by
  obtain ⟨a,b,c,d,e⟩:=all_cap s x hm
  let t:=A s x
  have T:1≤t:=a_one s x
  have tp:=zero_le_one.trans T
  have H1:t≤t^4:=by simpa only [pow_one] using pow_le_pow_right₀ T (show 1≤4 by decide)
  have H2:t^2≤t^4:=pow_le_pow_right₀ T (by decide)
  have H3:t^3≤t^4:=pow_le_pow_right₀ T (by decide)
  have B1:|L1 s x m|^4≤t^4:=pow_le_pow_left₀ (abs_nonneg _) b 4
  have B2:|L1 s x m|^3≤t^4:=(pow_le_pow_left₀ (abs_nonneg _) b 3).trans H3
  have B3:|L2 s x m|^2≤t^4:=(pow_le_pow_left₀ (abs_nonneg _) c 2).trans H2
  have B4:|L1 s x m| *|L2 s x m|≤t^4:=(mul_le_mul b c (abs_nonneg _) tp).trans (by simpa only [sq] using H2)
  have B5:|L1 s x m| *|L3 s x m|≤t^4:=(mul_le_mul b d (abs_nonneg _) tp).trans (by simpa only [sq] using H2)
  have B6:|L1 s x m|^2*|L2 s x m|≤t^4:=(mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) b 2) c (abs_nonneg _) (sq_nonneg t)).trans (by simpa only [pow_succ t 2] using H3)
  have D:=d.trans H1;have E₄:=e.trans H1
  change |F s m x*_|≤15*t^5 ∧ |F s m x*_|≤15*t^5
  rw [abs_mul,abs_mul]
  constructor
  · apply (mul_le_mul a (d:=15*t^4) _ (abs_nonneg _) tp).trans (le_of_eq (by ring))
    calc |L1 s x m^3+3*L1 s x m*L2 s x m+L3 s x m|
         ≤ |L1 s x m^3|+|3*L1 s x m*L2 s x m|+|L3 s x m|:=by grw [abs_add_le,abs_add_le]
       _≤_:=by simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num:0≤(3:ℝ))]
               linarith only [B2,B4,D,show 0≤t^4 by positivity]
  · apply (mul_le_mul a (d:=15*t^4) _ (abs_nonneg _) tp).trans (le_of_eq (by ring))
    calc |L1 s x m^4+6*L1 s x m^2*L2 s x m+3*L2 s x m^2+4*L1 s x m*L3 s x m+L4 s x m|
         ≤ |L1 s x m^4|+|6*L1 s x m^2*L2 s x m|+|3*L2 s x m^2|+|4*L1 s x m*L3 s x m|+|L4 s x m| := by
             grw [abs_add_le,abs_add_le,abs_add_le,abs_add_le]
       _≤_:=by simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num:0≤(6:ℝ)),
                 abs_of_nonneg (by norm_num:0≤(3:ℝ)),abs_of_nonneg (by norm_num:0≤(4:ℝ))]
               linarith only [B1,B3,B5,B6,E₄]

theorem major_int (N:ℕ)(s:ℝ):Integrable (major (N:=N) s) (weylMeasure N) := by
  refine ((size_exp N (5*C N s)).const_mul (15*(1+bound N)^5*exp (5*C N s))).congr (Eventually.of_forall fun x↦?_)
  unfold major A E
  rw [mul_pow,←Real.exp_natCast_mul,show (5:ℕ)* (C N s*(size x+1))=5*C N s+5*C N s*size x by norm_num;ring,exp_add]
  ring

#print axioms moments_bound
end AdS5CFT4.SUSY.SphereFourth
