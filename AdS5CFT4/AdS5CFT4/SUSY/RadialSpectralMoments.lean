import AdS5CFT4.SUSY.RadialSpectralLaplaceInverse
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Actual differentiated radial spectral sum. At any
strictly positive radial time, exponential damping controls
every polynomial energy moment uniformly in a neighborhood.
The termwise derivatives use the original summable reference
measure, not a finite truncation or formal differentiation. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialSpectralInverse
open Real Filter Set
open scoped Topology Classical

def momentCell(f:ℝ→ℝ)(k:ℕ)(e t:ℝ):ℝ:=f e*(e^k*exp (-t*e))
def moment(f:ℝ→ℝ)(k:ℕ)(t:ℝ):ℝ:=∑'e,momentCell f k e t
def momentBound(k:ℕ)(a:ℝ):ℝ:=(k.factorial:ℝ)/a^k

lemma moment_zero (f:ℝ→ℝ)(t:ℝ):moment f 0 t=laplace f t:=by
  simp [moment,momentCell,laplace]

lemma momentBound_nonneg(k:ℕ){a:ℝ}(A:0<a):0≤momentBound k a:=by
  unfold momentBound;positivity

lemma energy_moment_bound (k:ℕ){a t e:ℝ}(A:0<a)(T:a≤t)(E:0≤e):
    e^k*exp (-t*e)≤momentBound k a:=by
  have F:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have B: (a*e)^k≤exp (a*e)*(k.factorial:ℝ):=
    (div_le_iff₀ F).mp (pow_div_factorial_le_exp (a*e) (mul_nonneg A.le E) k)
  have C:=mul_le_mul_of_nonneg_right B (exp_pos (-(a*e))).le
  rw [mul_pow,mul_assoc] at C
  have D:exp (a*e)*(k.factorial:ℝ)*exp (-(a*e))=(k.factorial:ℝ):=by
    rw [mul_comm (exp (a*e)) _,mul_assoc,←exp_add,add_neg_cancel,exp_zero,mul_one]
  rw [D] at C
  calc
    e^k*exp (-t*e)≤e^k*exp (-(a*e)):=mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right T E])) (pow_nonneg E _)
    _≤momentBound k a:=by
      unfold momentBound
      rw [le_div_iff₀ (pow_pos A _)]
      rwa [mul_comm]

lemma moment_norm_bound (f:ℝ→ℝ)(L:∀e<0,f e=0)(k:ℕ){a t:ℝ}
    (A:0<a)(T:a≤t)(e:ℝ):‖momentCell f k e t‖≤‖f e‖*momentBound k a:=by
  by_cases H:e<0
  · simp [momentCell,L e H]
  · rw [momentCell,norm_mul,Real.norm_of_nonneg (mul_nonneg (pow_nonneg (le_of_not_gt H) _) (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (energy_moment_bound k A T (le_of_not_gt H)) (norm_nonneg _)

theorem actual_moment_summable (f:ℝ→ℝ)(F:Summable fun e=>‖f e‖)(L:∀e<0,f e=0)
    (k:ℕ){t:ℝ}(T:0<t):Summable (momentCell f k · t):=
  (F.mul_right (momentBound k t)).of_norm_bounded (moment_norm_bound f L k T le_rfl)

lemma moment_cell_derivative(f:ℝ→ℝ)(k:ℕ)(e t:ℝ):
    HasDerivAt (momentCell f k e) (-momentCell f (k+1) e t) t:=by
  have D:HasDerivAt (fun x:ℝ=> -x*e) (-e) t:=by
    simpa using ((hasDerivAt_id t).neg.mul_const e)
  convert (D.exp.const_mul (f e*e^k)) using 1
  · funext x;unfold momentCell;ring
  · unfold momentCell
    rw [pow_succ];ring

theorem actual_moment_derivative(f:ℝ→ℝ)(F:Summable fun e=>‖f e‖)(L:∀e<0,f e=0)
    (k:ℕ){t:ℝ}(T:0<t):
    HasDerivAt (moment f k) (-moment f (k+1) t) t:=by
  have A:0<t/2:=by linarith
  have M:t∈Ioi (t/2):=by exact mem_Ioi.mpr (by linarith)
  have D:=hasDerivAt_tsum_of_isPreconnected (t:=Ioi (t/2)) (y₀:=t)
    (g:=momentCell f k) (g':=fun e y=>-momentCell f (k+1) e y)
    (F.mul_right (momentBound (k+1) (t/2))) isOpen_Ioi (convex_Ioi (t/2)).isPreconnected
    (fun e y _=>moment_cell_derivative f k e y)
    (fun e y hy=>by rw [norm_neg];exact moment_norm_bound f L (k+1) A (le_of_lt hy) e)
    M (actual_moment_summable f F L k T) M
  rw [tsum_neg] at D
  exact D

#print axioms energy_moment_bound
#print axioms actual_moment_summable
#print axioms actual_moment_derivative
end AdS5CFT4.SUSY.RadialSpectralInverse
