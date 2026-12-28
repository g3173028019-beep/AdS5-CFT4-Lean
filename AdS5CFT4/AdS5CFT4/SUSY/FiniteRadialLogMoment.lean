import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Spectral curvature of a finite physical radial correlator

For nonnegative measured weights, all finite scaling-time
moments are actual functions. The curvature of the logarithm
is a positive variance; it is strictly positive whenever the
source overlaps two different energies. This is not a single
effective anomalous dimension for a mixed operator.
-/
noncomputable section
namespace AdS5CFT4.SUSY.FiniteRadial
open Finset
open scoped BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def moment (w E:ι→ℝ)(k:ℕ)(t:ℝ):ℝ:=∑ i,w i*(E i)^k*Real.exp (-t*E i)

lemma moment_jet (w E:ι→ℝ)(k:ℕ)(t:ℝ):
    HasDerivAt (moment w E k) (-moment w E (k+1) t) t := by
  have H(i:ι):HasDerivAt (fun x:ℝ=>w i*(E i)^k*Real.exp (-x*E i))
      (-w i*(E i)^(k+1)*Real.exp (-t*E i)) t := by
    have J:HasDerivAt (fun x:ℝ=> -x*E i) (-E i) t:=by
      simpa using ((hasDerivAt_id t).neg.mul_const (E i))
    have D:=(Real.hasDerivAt_exp (-t*E i)).comp t J
    convert D.const_mul (w i*(E i)^k) using 1
    simp [pow_succ]
    ring
  unfold moment
  convert HasDerivAt.fun_sum (u:=(univ:Finset ι)) (fun i _=>H i) using 1
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  ring

lemma moment_positive (w E:ι→ℝ)(h:∀i,0≤w i)(P:∃i,0<w i)(t:ℝ):
    0<moment w E 0 t:=by
  obtain ⟨i,hi⟩:=P
  unfold moment
  refine sum_pos' (fun j hj=>?_) ⟨i,mem_univ _,?_⟩
  · simp only [pow_zero,mul_one]
    exact mul_nonneg (h j) (Real.exp_pos _).le
  · simp only [pow_zero,mul_one]
    exact mul_pos hi (Real.exp_pos _)

lemma pair_identity (z E:ι→ℝ):
    (∑ i,z i)*(∑ i,z i*(E i)^2)-(∑ i,z i*E i)^2 =
      (1/2)*(∑ i,∑ j,z i*z j*(E i-E j)^2) := by
  have H(i j:ι):z i*z j*(E i-E j)^2=
      (z i*(E i)^2)*z j + z i*(z j*(E j)^2)-2*((z i*E i)*(z j*E j)):=by ring
  simp_rw [H,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul]
  ring

theorem actual_moment_variance (w E:ι→ℝ)(t:ℝ):
    moment w E 0 t*moment w E 2 t-moment w E 1 t^2=
      (1/2)*(∑ i,∑ j,(w i*Real.exp (-t*E i))*(w j*Real.exp (-t*E j))*
        (E i-E j)^2) := by
  unfold moment
  have H:=pair_identity (fun i=>w i*Real.exp (-t*E i)) E
  simp only [pow_zero,mul_one,pow_one] 
  have M (k:ℕ): (∑ i,w i*E i^k*Real.exp (-t*E i)) =
      ∑ i,w i*Real.exp (-t*E i)*E i^k := by
    apply sum_congr rfl
    intro i hi
    ring
  rw [M 2]
  simp only [show (∑ i,w i*E i*Real.exp (-t*E i))=
      ∑ i,w i*Real.exp (-t*E i)*E i by
      simpa using M 1]
  exact H

theorem variance_nonneg (w E:ι→ℝ)(h:∀i,0≤w i)(t:ℝ):
    0≤moment w E 0 t*moment w E 2 t-moment w E 1 t^2:=by
  rw [actual_moment_variance]
  exact mul_nonneg (by norm_num) (sum_nonneg fun i _=>sum_nonneg fun j _=>
    mul_nonneg (mul_nonneg (mul_nonneg (h i) (Real.exp_pos _).le)
      (mul_nonneg (h j) (Real.exp_pos _).le)) (sq_nonneg _))

theorem variance_strict (w E:ι→ℝ)(h:∀i,0≤w i)
    (i j:ι)(hi:0<w i)(hj:0<w j)(d:E i≠E j)(t:ℝ):
    0<moment w E 0 t*moment w E 2 t-moment w E 1 t^2:=by
  rw [actual_moment_variance]
  apply mul_pos (by norm_num : (0:ℝ)<1/2)
  refine sum_pos' (fun a ha=>?_) ⟨i,mem_univ _,?_⟩
  ·
    exact sum_nonneg fun b _=>mul_nonneg (mul_nonneg (mul_nonneg (h a) (Real.exp_pos _).le)
      (mul_nonneg (h b) (Real.exp_pos _).le)) (sq_nonneg _)
  · refine sum_pos' (fun b hb=>?_) ⟨j,mem_univ _,?_⟩
    ·
      exact mul_nonneg (mul_nonneg (mul_nonneg (h i) (Real.exp_pos _).le)
        (mul_nonneg (h b) (Real.exp_pos _).le)) (sq_nonneg _)
    · exact mul_pos (mul_pos (mul_pos hi (Real.exp_pos _)) (mul_pos hj (Real.exp_pos _)))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr d))

lemma actual_log_deriv (w E:ι→ℝ)(h:∀i,0≤w i)(P:∃i,0<w i)(t:ℝ):
    HasDerivAt (fun t=>Real.log (moment w E 0 t))
      (-moment w E 1 t/moment w E 0 t) t := by
  have Z:=moment_positive w E h P t
  have J:= (Real.hasDerivAt_log Z.ne').comp t (moment_jet w E 0 t)
  convert J using 1 <;> first | rfl | ring

theorem actual_log_curvature (w E:ι→ℝ)(h:∀i,0≤w i)(P:∃i,0<w i)(t:ℝ):
    deriv (deriv (fun t=>Real.log (moment w E 0 t))) t=
      (moment w E 0 t*moment w E 2 t-moment w E 1 t^2)/(moment w E 0 t)^2 := by
  have A:deriv (fun t=>Real.log (moment w E 0 t))=
      fun t=>-moment w E 1 t/moment w E 0 t:=by
    funext t
    exact (actual_log_deriv w E h P t).deriv
  rw [A]
  have Z:=moment_positive w E h P t
  have D:=((moment_jet w E 1 t).fun_neg.fun_div (moment_jet w E 0 t) Z.ne')
  rw [D.deriv]
  norm_num
  ring

#print axioms actual_log_deriv
#print axioms actual_log_curvature
#print axioms variance_strict
end AdS5CFT4.SUSY.FiniteRadial
