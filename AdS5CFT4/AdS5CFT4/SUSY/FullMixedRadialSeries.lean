import AdS5CFT4.SUSY.FullMixedRadialEvolution
import AdS5CFT4.SUSY.FiniteRadialLogMoment
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # All genuine leading logarithms from the original H₂

Every Taylor coefficient of the finite-color radial response
is the measured k-th power of the literal normal-ordered H₂ on
the physical operator, not an inferred scalar anomalous dimension.
The whole leading-log series is convergent for every real
scaling time, using the true finite spectral weights.
-/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixedRadial
open FullMixed Finset FiniteRadial
open scoped BigOperators Classical ComplexConjugate
variable {K L N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

lemma actual_eigen_power (h:LPair K L→LPair K L→ℂ)
    (F:ι→Mix K L N)(E:ι→ℝ)(D:∀i,H h (F i)=(E i:ℂ) • F i)
    (i:ι)(k:ℕ):((H h)^k) (F i)=(E i:ℂ)^k • F i:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [pow_succ',Module.End.mul_apply,ih,map_smul,D,smul_smul]
    rw [pow_succ]
    
theorem actual_H_moment (h:LPair K L→LPair K L→ℂ)
    (F:ι→Mix K L N)(E:ι→ℝ)(D:∀i,H h (F i)=(E i:ℂ) • F i)
    (v:Mix K L N)(V:v=∑ i,gram (F i) v • F i)(k:ℕ):
    gram v (((H h)^k) v)=(moment (weight F v) E k 0:ℂ) := by
  have P:((H h)^k) v=∑ i,(gram (F i) v*(E i:ℂ)^k) • F i := by
    have A:=congrArg (fun x=>((H h)^k) x) V
    simp only [map_sum,map_smul,actual_eigen_power h F E D,smul_smul] at A
    exact A
  rw [P]
  unfold moment
  simp only [zero_mul,neg_zero,Real.exp_zero,mul_one]
  push_cast
  change gramRight v (∑ i,(gram (F i) v*(E i:ℂ)^k) • F i)=_
  simp only [map_sum,map_smul,gramRight,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul]
  apply sum_congr rfl
  intro i hi
  rw [←gram_hermitian (F i) v]
  unfold weight
  have C:=Complex.mul_conj (gram (F i) v)
  change (gram (F i) v*(E i:ℂ)^k)*conj (gram (F i) v)=_
  rw [←C]
  ring

theorem actual_power_series (F:ι→Mix K L N)(E:ι→ℝ)(v:Mix K L N)(t:ℝ):
    HasSum (fun k:ℕ=>(-t)^k/(k.factorial:ℝ)*moment (weight F v) E k 0)
      (readout F E v t) := by
  have A(i:ι):HasSum (fun k:ℕ=>weight F v i*((-t*E i)^k/(k.factorial:ℝ)))
      (weight F v i*Real.exp (-t*E i)):=by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-t*E i)).mul_left _
  unfold readout
  convert (hasSum_sum (s:=univ) (fun i _=>A i)) using 1
  funext k
  unfold moment
  simp only [zero_mul,neg_zero,Real.exp_zero,mul_one]
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_pow]
  ring

theorem measured_leading_log_series (h:LPair K L→LPair K L→ℂ)
    (F:ι→Mix K L N)(E:ι→ℝ)(D:∀i,H h (F i)=(E i:ℂ) • F i)
    (v:Mix K L N)(V:v=∑ i,gram (F i) v • F i)(t:ℝ):
    HasSum (fun k:ℕ=>(-t)^k/(k.factorial:ℝ)*(gram v (((H h)^k) v)).re)
      (gram v (evolution F E t v)).re := by
  simp_rw [actual_H_moment h F E D v V,actual_measured_readout,Complex.ofReal_re]
  exact actual_power_series F E v t

#print axioms actual_H_moment
#print axioms measured_leading_log_series
end AdS5CFT4.SUSY.FullMixedRadial
