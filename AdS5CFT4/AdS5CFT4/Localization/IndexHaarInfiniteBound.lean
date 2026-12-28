import AdS5CFT4.Localization.IndexHaarExponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Rank-independent analytic domination from the actual all-colour
Weyl moments, not a replacement of finite-N traces by independent
Gaussian variables. A uniform positive headroom q<1 gives a common
exponential upper bound for every finite winding cutoff. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset MeasureTheory Filter SchurGas Real
open scoped Topology
noncomputable section

theorem finite_index_nonneg (N:ℕ){K:ℕ}(c:Fin K→ℝ):0≤finiteIndex N c:=by
  unfold finiteIndex
  apply integral_nonneg
  intro x
  exact mul_nonneg (by unfold realDensity;positivity) (exp_nonneg _)

theorem finite_index_upper (N:ℕ){K:ℕ}(c:Fin K→ℝ)(H:∀i,|c i|<1):
    finiteIndex N c≤∏i:Fin K,(1-|c i|)⁻¹:=by
  let f: (Fin K→ℕ)→ℝ:=fun m=>expCoefficient c m*realMoment N m
  let g: (Fin K→ℕ)→ℝ:=fun m=>∏i:Fin K,|c i|^(m i)
  have S:Summable g:=(geometric_multi K (fun i=>|c i|) (fun i=>by simpa using H i)).summable
  have M(m:Fin K→ℕ):‖f m‖≤g m:=by
    unfold f g
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (realMoment_nonneg N m),←abs_cancel]
    exact mul_le_mul_of_nonneg_left (realMoment_upper N m) (abs_nonneg _)
  have T:Summable f:=(S.of_norm_bounded M)
  have L:∀m,f m≤g m:=fun m=>(le_abs_self (f m)).trans (M m)
  rw [actual_index_series N c H,←(geometric_multi K (fun i=>|c i|) (fun i=>by simpa using H i)).tsum_eq]
  exact T.tsum_le_tsum L S

theorem minus_log_upper {q a:ℝ}(Q:q<1)(A:|a|≤q):
    -log (1-a)≤|a|/(1-q):=by
  have H:a≤q:=(le_abs_self a).trans A
  have P:0<1-a:=by linarith
  have R:0<1-q:=by linarith
  calc
    _=log ((1-a)⁻¹):=(log_inv _).symm
    _≤(1-a)⁻¹-1:=log_le_sub_one_of_pos (inv_pos.mpr P)
    _=a/(1-a):=by field_simp [P.ne'];ring
    _≤|a|/(1-a):=div_le_div_of_nonneg_right (le_abs_self a) P.le
    _≤|a|/(1-q):=div_le_div_of_nonneg_left (abs_nonneg _) R (by linarith)

theorem log_abs_bound {q a:ℝ}(Q:q<1)(A:|a|≤q):
    |-log (1-a)|≤|a|/(1-q):=by
  have HA:a≤q:=(le_abs_self a).trans A
  have Q0:0≤q:=(abs_nonneg _).trans A
  have P:0<1-a:=by linarith
  have Pq:0<1-q:=by linarith
  have E:=minus_log_upper Q A
  rw [abs_le]
  refine ⟨?_,E⟩
  have H:=log_le_sub_one_of_pos P
  have J:|a|≤|a|/(1-q):=by
    apply (le_div_iff₀ Pq).2
    nlinarith [mul_nonneg (abs_nonneg a) Q0]
  linarith [neg_abs_le a]

theorem finite_product_log {K:ℕ}(c:Fin K→ℝ)(H:∀i,|c i|<1):
    (∏i:Fin K,(1-c i)⁻¹)=exp (∑i:Fin K,-log (1-c i)):=by
  rw [Real.exp_sum]
  apply prod_congr rfl
  intro i _
  rw [exp_neg,exp_log (by linarith [(le_abs_self (c i)).trans_lt (H i)])]

theorem finite_domination (N:ℕ){K:ℕ}(c:Fin K→ℝ)(q U:ℝ)(Q:q<1)
    (H:∀i,|c i|≤q)(HU:∑i:Fin K,|c i|≤U):
    finiteIndex N c≤exp (U/(1-q)):=by
  have HH(i:Fin K):|c i|<1:=(H i).trans_lt Q
  apply (finite_index_upper N c HH).trans
  rw [finite_product_log (fun i=>|c i|) (fun i=>by simpa using HH i)]
  apply exp_le_exp.mpr
  have E:∑i:Fin K,-log (1-|c i|)≤∑i:Fin K,|c i|/(1-q):=by
    apply sum_le_sum;intro i _
    simpa only [abs_abs] using minus_log_upper Q (show abs (abs (c i))≤q by simpa using H i)
  rw [←sum_div] at E
  exact E.trans (div_le_div_of_nonneg_right HU (by linarith))

#print axioms finite_index_upper
#print axioms log_abs_bound
#print axioms finite_domination
end
end AdS5CFT4.Localization.IndexHaarStable
