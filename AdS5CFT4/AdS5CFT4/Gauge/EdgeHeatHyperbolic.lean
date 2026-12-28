import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic
/-! Quantitative hyperbolic Taylor estimates on the entire positive
axis. They will control the exact telescoping heat trace on S²,
not an asymptotic fit to a finite spectral cutoff. -/
noncomputable section
namespace AdS5CFT4.Gauge.EdgeHeat
open Real Filter Finset
open scoped Nat

def sinhc(x:ℝ):ℝ:=sinh x/x
theorem cosh_exp {x:ℝ}(hx:0≤x):cosh x≤exp x:=by
  rw [cosh_eq]
  have E:exp (-x)≤exp x:=exp_le_exp.mpr (by linarith)
  linarith

private theorem sinhc_series {x:ℝ}(hx:0<x):
    HasSum (fun n:ℕ=>x^(2*n)/((2*n+1)!:ℝ)) (sinhc x):=by
  have J:=(Real.hasSum_sinh x).div_const x
  apply J.congr_fun
  intro n
  rw [pow_succ]
  field_simp [hx.ne'] <;>ring

theorem sinhc_remainder {x:ℝ}(hx:0<x):
    0≤sinhc x-1-x^2/6 ∧ sinhc x-1-x^2/6≤x^4*exp x:=by
  have S:=sinhc_series hx
  let z:=fun n:ℕ=>x^(2*n)/((2*n+1)!:ℝ)
  have hs:Summable z:=S.summable
  have e:=hs.sum_add_tsum_nat_add 2
  change (∑ i∈range 2,z i)+∑' i,z (i+2)=∑' i,z i at e
  rw [S.tsum_eq] at e
  have A:sinhc x-1-x^2/6=∑' i,z (i+2):=by
    norm_num [Finset.sum_range_succ,z] at e
    linarith
  rw [A]
  constructor
  · exact tsum_nonneg fun n=>by unfold z;positivity
  · have bound(n:ℕ):z (n+2)≤x^4*(x^(2*n)/((2*n)!:ℝ)):=by
      unfold z
      rw [show 2*(n+2)=4+2*n by omega,pow_add]
      have F:((2*n)!:ℝ)≤((4+2*n+1)!:ℝ):=by
        exact_mod_cast Nat.factorial_le (show 2*n≤4+2*n+1 by omega)
      have F0:0<((2*n)!:ℝ):=by exact_mod_cast Nat.factorial_pos (2*n)
      have F1:0<((4+2*n+1)!:ℝ):=by exact_mod_cast Nat.factorial_pos _
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) F0 F) (by positivity)
    have sumtail:=((Real.hasSum_cosh x).summable.mul_left (x^4))
    have S':Summable (fun n=>z (n+2)):=Summable.of_nonneg_of_le (fun n=>by unfold z;positivity) bound sumtail
    calc
      _≤∑' n:ℕ,x^4*(x^(2*n)/((2*n)!:ℝ)):=S'.tsum_le_tsum bound sumtail
      _=x^4*cosh x:=by rw [tsum_mul_left,(Real.hasSum_cosh x).tsum_eq]
      _≤x^4*exp x:=mul_le_mul_of_nonneg_left (cosh_exp hx.le) (by positivity)

theorem cosh_remainder {x:ℝ}(hx:0≤x):
    0≤cosh x-1 ∧ cosh x-1≤x^2*exp x:=by
  let z:=fun n:ℕ=>x^(2*n)/((2*n)!:ℝ)
  have S:=Real.hasSum_cosh x
  have E:=S.summable.sum_add_tsum_nat_add 1
  rw [S.tsum_eq] at E
  have A:cosh x-1=∑' n,z (n+1):=by norm_num [Finset.sum_range_succ,z] at E ⊢;linarith
  rw [A]
  constructor
  · exact tsum_nonneg fun n=>by unfold z;positivity
  · have bound(n:ℕ):z (n+1)≤x^2*z n:=by
      unfold z
      rw [show 2*(n+1)=2+2*n by omega,pow_add,mul_div_assoc]
      have F:((2*n)!:ℝ)≤((2+2*n)!:ℝ):=by
        exact_mod_cast Nat.factorial_le (show 2*n≤2+2*n by omega)
      have F0:0<((2*n)!:ℝ):=by exact_mod_cast Nat.factorial_pos (2*n)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) F0 F) (by positivity)
    have T:Summable (fun n=>x^2*z n):=S.summable.mul_left _
    have S':Summable (fun n=>z (n+1)):=Summable.of_nonneg_of_le (fun n=>by unfold z;positivity) bound T
    calc
      _≤∑' n:ℕ,x^2*z n:=S'.tsum_le_tsum bound T
      _=x^2*cosh x:=by rw [tsum_mul_left];exact congrArg (fun t=>x^2*t) S.tsum_eq
      _≤x^2*exp x:=mul_le_mul_of_nonneg_left (cosh_exp hx) (by positivity)

#print axioms sinhc_remainder
#print axioms cosh_remainder
end AdS5CFT4.Gauge.EdgeHeat
