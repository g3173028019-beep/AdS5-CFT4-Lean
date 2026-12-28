import AdS5CFT4.Protected.ScalarKLDensity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination

/-! Actual integer-Δ momentum spectral logarithm. For m=Δ−2≥0,
the cutoff Stieltjes transform is the literal integral
∫₀^Λ μ^m/(μ+P)dμ. Subtract local cutoff-dependent polynomials
of P=p_E² and the log Λ term, then take Λ→∞. This fixes the
nonlocal logarithm, while adding a finite polynomial gives an
equally valid subtraction scheme. No value of a divergent
unsubtracted momentum-space integral is assigned. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Filter Real
open scoped Topology

def cut(m:ℕ)(L P:ℝ):ℝ:=∫u in (0:ℝ)..L,u^m/(u+P)
def counter(L:ℝ):ℕ→Polynomial ℝ
  | 0 => Polynomial.C (Real.log L)
  | m+1 => Polynomial.C (L^(m+1)/(m+1:ℝ))-Polynomial.X*counter L m
lemma counter_degree(L:ℝ)(m:ℕ):(counter L m).natDegree≤m:=by
  induction m with
  |zero=>simp [counter]
  |succ m ih=>
    rw [counter]
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · exact (Polynomial.natDegree_mul_le).trans (by simp;omega)
lemma cut_integrable(m:ℕ)(L P:ℝ)(hL:0≤L)(hP:0<P):
    IntervalIntegrable (fun u:ℝ=>u^m/(u+P)) volume 0 L:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hL]
  apply (continuous_pow _).continuousOn.div ((continuous_id.add continuous_const).continuousOn)
  intro u hu;exact (add_pos_of_nonneg_of_pos hu.1 hP).ne'
lemma cut_zero(L P:ℝ)(hL:0≤L)(hP:0<P):
    cut 0 L P=Real.log (L+P)-Real.log P:=by
  unfold cut
  simp only [pow_zero,one_div]
  have H(u:ℝ)(hu:u∈uIcc 0 L):HasDerivAt (fun v:ℝ=>Real.log (v+P)) (u+P)⁻¹ u:=by
    rw [uIcc_of_le hL] at hu
    have H:0<u+P:=add_pos_of_nonneg_of_pos hu.1 hP
    convert (Real.hasDerivAt_log H.ne').comp u ((hasDerivAt_id u).add_const P) using 1 <;>first | rfl | simp
  have I:IntervalIntegrable (fun u:ℝ=>(u+P)⁻¹) volume 0 L:=by
    simpa [one_div] using cut_integrable 0 L P hL hP
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H I,zero_add]
lemma cut_succ(m:ℕ)(L P:ℝ)(hL:0≤L)(hP:0<P):
    cut (m+1) L P=L^(m+1)/(m+1:ℝ)-P*cut m L P:=by
  unfold cut
  have E:(∫u:ℝ in 0..L,u^(m+1)/(u+P))=∫u:ℝ in 0..L,u^m-P*(u^m/(u+P)):=by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hL] at hu
    have H:0<u+P:=add_pos_of_nonneg_of_pos hu.1 hP
    change u^(m+1)/(u+P)=u^m-P*(u^m/(u+P))
    rw [pow_succ];field_simp [H.ne'] <;>ring
  rw [E,intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((cut_integrable m L P hL hP).const_mul _),intervalIntegral.integral_const_mul,integral_pow]
  norm_num
theorem literal_cutoff_subtraction(m:ℕ)(L P:ℝ)(hL:0<L)(hP:0<P):
    cut m L P-(counter L m).eval P=(-P)^m*(Real.log (L+P)-Real.log L-Real.log P):=by
  induction m with
  |zero=>rw [cut_zero L P hL.le hP,counter,Polynomial.eval_C,pow_zero,one_mul];ring
  |succ m ih=>
    rw [cut_succ m L P hL.le hP,counter,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,pow_succ]
    linear_combination (-P)*ih
theorem integer_log_limit(m:ℕ)(P:ℝ)(hP:0<P):
    Tendsto (fun L:ℝ=>cut m L P-(counter L m).eval P) atTop
      (𝓝 (-(-P)^m*Real.log P)):=by
  have A:Tendsto (fun L:ℝ=>P/L) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul P
  have B:Tendsto (fun L:ℝ=>1+P/L) atTop (𝓝 (1:ℝ)):=by simpa using tendsto_const_nhds.add A
  have C:Tendsto (fun L:ℝ=>Real.log (1+P/L)) atTop (𝓝 0):=by simpa [Function.comp_def] using (Real.continuousAt_log (one_ne_zero: (1:ℝ)≠0)).tendsto.comp B
  have D:Tendsto (fun L:ℝ=>(-P)^m*(Real.log (1+P/L)-Real.log P)) atTop (𝓝 (-(-P)^m*Real.log P)):=by
    simpa [zero_sub,mul_neg,neg_mul] using (C.sub_const (Real.log P)).const_mul ((-P)^m)
  apply D.congr'
  show (fun L:ℝ=>(-P)^m*(Real.log (1+P/L)-Real.log P))=ᶠ[atTop] (fun L:ℝ=>cut m L P-(counter L m).eval P) 
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [literal_cutoff_subtraction m L P hL hP]
  have E:1+P/L=(L+P)/L:=by field_simp [hL.ne'] <;>ring
  rw [E,Real.log_div (add_pos hL hP).ne' hL.ne']
/-- Arbitrary finite polynomial scheme term. The degree bound
corresponds to local contact terms of the relevant subtraction
order, but the mathematical limit statement needs no degree
bound and thus cannot secretly select one scheme. -/
theorem finite_scheme_shift(m:ℕ)(P:ℝ)(hP:0<P)(contact:Polynomial ℝ):
    Tendsto (fun L:ℝ=>cut m L P-(counter L m).eval P+contact.eval P) atTop
      (𝓝 (-(-P)^m*Real.log P+contact.eval P)):=(integer_log_limit m P hP).add_const _
#print axioms counter_degree
#print axioms literal_cutoff_subtraction
#print axioms integer_log_limit
#print axioms finite_scheme_shift
end AdS5CFT4.Protected.ScalarKL
