import AdS5CFT4.Moduli.LLMQuantumSlopeCovariance
import Mathlib.Analysis.Calculus.MeanValue
/-! Actual radial Husimi derivative of an arbitrary finite occupation
projector. Coherent oscillator radial coordinate r has t=r². This
bound controls a true finite-rank transition, not a proposed
quantum smoothing metric at the degenerate boundary. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Slope
open Real Filter Finset
open scoped Topology BigOperators

theorem weight_diff(n:ℕ):Differentiable ℝ (fun t=>weight t n):=by
  unfold weight
  fun_prop

theorem weight_jet {t:ℝ}(tp:0<t)(n:ℕ):
    HasDerivAt (fun s=>weight s n) (((n:ℝ)-t)*weight t n/t) t:=by
  unfold weight
  have E:HasDerivAt (fun s:ℝ=>exp (-s)) (-exp (-t)) t:=by simpa using ((hasDerivAt_id' t).neg.exp)
  have D:=((E.fun_mul ((hasDerivAt_id' t).fun_pow n)).div_const (n.factorial:ℝ))
  apply D.congr_deriv
  cases n with
  | zero=>simp;field_simp [tp.ne']
  | succ k=>
    simp only [Nat.cast_succ,Nat.succ_sub_one]
    rw [pow_succ]
    field_simp [tp.ne'] <;>ring

theorem profile_diff(S:Finset ℕ):Differentiable ℝ (profile S):=by
  unfold profile
  exact Differentiable.fun_sum (fun n _=>weight_diff n)

theorem profile_jet(S:Finset ℕ){t:ℝ}(tp:0<t):
    HasDerivAt (profile S) (cov S t/t) t:=by
  have E:HasDerivAt (profile S) (∑n∈S,((n:ℝ)-t)*weight t n/t) t:=by
    unfold profile
    exact HasDerivAt.fun_sum (fun n _=>weight_jet tp n)
  apply E.congr_deriv
  rw [cov,Finset.sum_div]

def radial(S:Finset ℕ)(r:ℝ):ℝ:=profile S (r^2)
def actualRadial(S:Finset ℕ)(r:ℝ):ℝ:=coherentFill S (r:ℂ)

theorem true_radial(S:Finset ℕ)(r:ℝ):actualRadial S r=radial S r:=by
  unfold actualRadial radial
  rw [actual_profile,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem radial_diff(S:Finset ℕ):Differentiable ℝ (radial S):=by
  unfold radial
  exact (profile_diff S).comp (differentiable_id.pow 2)

theorem radial_jet(S:Finset ℕ){r:ℝ}(rn:r≠0):
    HasDerivAt (radial S) (2*cov S (r^2)/r) r:=by
  have D:=((hasDerivAt_id' r).fun_pow 2)
  apply ((profile_jet S (sq_pos_of_ne_zero rn)).comp r D).congr_deriv
  norm_num
  field_simp [rn] <;>ring

theorem radial_zero(S:Finset ℕ):HasDerivAt (radial S) 0 0:=by
  have D:HasDerivAt (fun r:ℝ=>r^2) 0 0:=by convert (hasDerivAt_id' (0:ℝ)).fun_pow 2 using 1 <;>norm_num
  have E:HasDerivAt (profile S) (deriv (profile S) 0) (0^2):=by
    simpa using ((profile_diff S) 0).hasDerivAt
  unfold radial
  convert E.comp (0:ℝ) D using 1 <;>norm_num [Function.comp_def]

theorem strong_radial_bound(S:Finset ℕ)(r:ℝ):
    (deriv (radial S) r)^2≤4*radial S r*(1-radial S r):=by
  have Q:=profile_range S (sq_nonneg r)
  by_cases z:r=0
  · subst r
    rw [(radial_zero S).deriv]
    have q:0≤radial S 0 ∧ radial S 0≤1:=Q
    have H:0≤(4:ℝ)*radial S 0*(1-radial S 0):=
      mul_nonneg (mul_nonneg (by norm_num) q.1) (sub_nonneg.mpr q.2)
    simpa using H
  · have T:=covariance_sq S (sq_pos_of_ne_zero z)
    rw [(radial_jet S z).deriv]
    unfold radial
    have E:(2*cov S (r^2)/r)^2=4*(cov S (r^2))^2/r^2:=by field_simp [z] <;>ring
    rw [E]
    apply (div_le_iff₀ (sq_pos_of_ne_zero z)).2
    nlinarith only [T]

theorem actual_unit_bound(S:Finset ℕ)(r:ℝ):|deriv (actualRadial S) r|≤1:=by
  have E:actualRadial S=radial S:=funext (true_radial S)
  rw [E]
  have H:=strong_radial_bound S r
  have g:4*radial S r*(1-radial S r)≤1:=by nlinarith [sq_nonneg (2*radial S r-1)]
  apply le_of_sq_le_sq _ (by norm_num)
  simpa [sq_abs] using H.trans g

/-- In literal dimensionless oscillator coordinates, a finite occupied
set's actual coherent symbol cannot change faster than unit slope,
uniformly in the number or arrangement of occupied levels. -/
theorem finite_rank_width(S:Finset ℕ){a b:ℝ}(ab:a≤b):
    |actualRadial S b-actualRadial S a|≤b-a:=by
  have E:actualRadial S=radial S:=funext (true_radial S)
  have D:Differentiable ℝ (actualRadial S):=by rw [E];exact radial_diff S
  have H:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=actualRadial S) (C:=1) (s:=Set.univ) (x:=a) (y:=b)
    (fun r _=>D r) (fun r _=>by rw [Real.norm_eq_abs];exact actual_unit_bound S r) (convex_univ : Convex ℝ (Set.univ:Set ℝ)) (by simp) (by simp)
  simpa only [Real.norm_eq_abs,one_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ab)] using H

#print axioms true_radial
#print axioms strong_radial_bound
#print axioms actual_unit_bound
#print axioms finite_rank_width
end AdS5CFT4.Moduli.LLM.Slope
