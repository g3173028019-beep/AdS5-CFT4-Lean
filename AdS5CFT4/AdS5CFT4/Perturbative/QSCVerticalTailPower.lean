import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Sharp enough analytic tail control for the actual
order-33 mixed-Q seed: positive real vertical height
satisfies sum 1/(x+1+k)^17 ≤ 1/x^16, without a heuristic
replacement of the discrete orbit by an integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Real Filter Finset
open scoped Topology

theorem inverse17_telescope(x:ℝ)(X:0<x):
    1/(x+1)^17≤1/x^16-1/(x+1)^16:=by
  have Y:0<x+1:=by linarith
  have A:x^15≤(x+1)^15:=pow_le_pow_left₀ X.le (by linarith) _
  have B:x^15*(x+1)≤(x+1)^15*(x+1):=mul_le_mul_of_nonneg_right A Y.le
  have C:x^15≤(x+1)^16-x^16:=by
    rw [←pow_succ] at B
    change x^15*(x+1)≤(x+1)^16 at B
    linarith [show x^15*(x+1)=x^16+x^15 by ring]
  have D:x^16≤(x+1)*((x+1)^16-x^16):=by
    calc
      x^16=x*x^15:=by ring
      _≤(x+1)*x^15:=mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg X.le _)
      _≤_:=mul_le_mul_of_nonneg_left C Y.le
  have E:1/x^16-1/(x+1)^16=((x+1)^16-x^16)/(x^16*(x+1)^16):=by
    field_simp [pow_ne_zero _ X.ne',pow_ne_zero _ Y.ne']
  rw [E]
  apply (div_le_div_iff₀ (pow_pos Y _) (mul_pos (pow_pos X _) (pow_pos Y _))).mpr
  rw [show (x+1)^17=(x+1)^16*(x+1) by ring]
  calc
    1*(x^16*(x+1)^16)=x^16*(x+1)^16:=one_mul _
    _≤((x+1)*((x+1)^16-x^16))*(x+1)^16:=mul_le_mul_of_nonneg_right D (pow_nonneg Y.le _)
    _=_:=by ring

theorem inverse17_summable(x:ℝ)(X:0<x):Summable (fun k:ℕ=>1/(x+1+(k:ℝ))^17):=by
  have H:Summable (fun k:ℕ=>1/((k:ℝ)+1)^17):=by
    have A:Summable (fun k:ℕ=>1/(k:ℝ)^17):=Real.summable_one_div_nat_pow.mpr (by norm_num)
    apply (A.comp_injective (Nat.succ_injective)).congr
    intro k
    simp [Function.comp_def,Nat.cast_succ]
  apply Summable.of_nonneg_of_le (fun k=>by positivity) _ H
  intro k
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  linarith

theorem inverse17_tail(x:ℝ)(X:0<x): (∑' k:ℕ,1/(x+1+(k:ℝ))^17)≤1/x^16:=by
  have S:=inverse17_summable x X
  have H(n:ℕ):(∑k∈range n,1/(x+1+(k:ℝ))^17)≤1/x^16-1/(x+(n:ℝ))^16:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [sum_range_succ]
      have P:0<x+(n:ℝ):=by positivity
      have J:=inverse17_telescope (x+(n:ℝ)) P
      push_cast
      rw [show x+↑n+1=x+1+↑n by ring] at J
      rw [show x+(↑n+1)=x+1+↑n by ring]
      exact (add_le_add ih J).trans_eq (by ring)
  apply le_of_tendsto' S.hasSum.tendsto_sum_nat
  intro n
  exact (H n).trans (sub_le_self _ (by positivity))

#print axioms inverse17_telescope
#print axioms inverse17_tail
end AdS5CFT4.Perturbative.QSC.MixedQ
