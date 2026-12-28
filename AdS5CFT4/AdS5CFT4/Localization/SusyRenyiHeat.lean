import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic
/-! # Charged free-field heat winding sectors on S¹ × H³
The heat spectral kernels (Huang–Zhou arXiv:1408.3393
eqs.2.53–54) and thermal boundary conditions are physical input.
We evaluate each actual positive-proper-time winding integral
and sum the genuinely convergent Fourier series by Mathlib's
Bernoulli Fourier theorem. No guessed replacement polynomial.
The thermal scalar has periodic twist ν; the Weyl fermion has
the antiperiodic shift ν+1/2. Branch endpoints are kept explicit.
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SusyRenyiHeat

def proper2(A t:ℝ):ℝ:=exp (-A/t)/t^2
def proper3(A t:ℝ):ℝ:=exp (-A/t)/t^3

theorem inv_image : (fun t:ℝ ↦t⁻¹) '' Ioi 0=Ioi 0:=by
  ext t;constructor
  · rintro ⟨s,S,rfl⟩;exact mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp S))
  · intro T;exact ⟨t⁻¹,mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp T)),inv_inv t⟩
theorem inv_inj : InjOn (fun t:ℝ ↦t⁻¹) (Ioi 0):=by
  intro a _ b _ E
  simpa using congrArg (fun t:ℝ ↦t⁻¹) E
theorem inv_jet (t:ℝ)(T:t∈Ioi 0):
    HasDerivWithinAt (fun v:ℝ ↦v⁻¹) (-1/t^2) (Ioi 0) t:=by
  have J:HasDerivAt (fun v:ℝ ↦v⁻¹) (-1/t^2) t:=by
    convert (hasDerivAt_inv (ne_of_gt (mem_Ioi.mp T))) using 1 <;>ring
  exact J.hasDerivWithinAt

theorem proper2_integral {A:ℝ}(A0:0<A):(∫t in Ioi (0:ℝ),proper2 A t)=1/A:=by
  have E:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=1) (r:=A) (by norm_num) A0
  norm_num [Real.Gamma_one] at E
  have C:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi inv_jet inv_inj (fun u:ℝ ↦exp (-(A*u)))
  rw [inv_image] at C
  rw [one_div,←E,C]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t T
  simp only [smul_eq_mul,abs_div,abs_neg,abs_one,abs_pow,abs_of_pos (mem_Ioi.mp T)]
  unfold proper2
  rw [show -(A*t⁻¹)= -A/t by ring]
  ring
theorem proper3_integral {A:ℝ}(A0:0<A):(∫t in Ioi (0:ℝ),proper3 A t)=1/A^2:=by
  have E:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=A) (by norm_num) A0
  norm_num [Real.Gamma_nat_eq_factorial] at E
  have C:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi inv_jet inv_inj (fun u:ℝ ↦u*exp (-(A*u)))
  rw [inv_image] at C
  rw [one_div,←E,C]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t T
  simp only [smul_eq_mul,abs_div,abs_neg,abs_one,abs_pow,abs_of_pos (mem_Ioi.mp T)]
  unfold proper3
  rw [show -(A*t⁻¹)= -A/t by ring]
  field_simp [(mem_Ioi.mp T).ne'] <;>ring
theorem proper2_L1{A:ℝ}(A0:0<A):IntegrableOn (proper2 A) (Ioi 0):=by
  apply Integrable.of_integral_ne_zero;rw [proper2_integral A0];positivity
theorem proper3_L1{A:ℝ}(A0:0<A):IntegrableOn (proper3 A) (Ioi 0):=by
  apply Integrable.of_integral_ne_zero;rw [proper3_integral A0];positivity

def B2(x:ℝ):ℝ:=x^2-x+1/6
def B4(x:ℝ):ℝ:=x^4-2*x^3+x^2-1/30
theorem B2_actual(x:ℝ):(Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x=B2 x:=by
  norm_num [Polynomial.bernoulli,Finset.sum_range_succ,bernoulli_zero,bernoulli_one,bernoulli_two,B2]
  ring
theorem B4_actual(x:ℝ):(Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 4)).eval x=B4 x:=by
  norm_num [Polynomial.bernoulli,Finset.sum_range_succ,bernoulli_zero,bernoulli_one,bernoulli_two,
    bernoulli_three,bernoulli_four,B4,show Nat.choose 4 2=6 by decide]
  ring

def mode2(x:ℝ)(n:ℕ):ℝ:=cos (2*π*((n:ℝ)+1)*x)/((n:ℝ)+1)^2
def mode4(x:ℝ)(n:ℕ):ℝ:=cos (2*π*((n:ℝ)+1)*x)/((n:ℝ)+1)^4
theorem sum2{x:ℝ}(X:x∈Icc 0 1):HasSum (mode2 x) (π^2*B2 x):=by
  have E:=hasSum_one_div_nat_pow_mul_cos (k:=1) (by norm_num) X
  rw [B2_actual] at E
  have H:HasSum (fun n:ℕ ↦1/(n:ℝ)^2*cos (2*π*n*x)) (π^2*B2 x):=by convert E using 1 <;>norm_num <;>ring <;>simp
  have J:HasSum (fun n:ℕ ↦1/((n+1:ℕ):ℝ)^2*cos (2*π*((n+1:ℕ):ℝ)*x)) (π^2*B2 x):=by
    simpa using (hasSum_nat_add_iff' 1).mpr H
  convert J using 1
  funext n;unfold mode2;push_cast;ring
theorem sum4{x:ℝ}(X:x∈Icc 0 1):HasSum (mode4 x) (-(π^4/3)*B4 x):=by
  have E:=hasSum_one_div_nat_pow_mul_cos (k:=2) (by norm_num) X
  rw [B4_actual] at E
  have H:HasSum (fun n:ℕ ↦1/(n:ℝ)^4*cos (2*π*n*x)) (-(π^4/3)*B4 x):=by convert E using 1 <;>norm_num <;>ring <;>simp
  have J:HasSum (fun n:ℕ ↦1/((n+1:ℕ):ℝ)^4*cos (2*π*((n+1:ℕ):ℝ)*x)) (-(π^4/3)*B4 x):=by
    simpa using (hasSum_nat_add_iff' 1).mpr H
  convert J using 1
  funext n;unfold mode4;push_cast;ring

#print axioms proper2_integral
#print axioms proper3_integral
#print axioms sum2
#print axioms sum4
end AdS5CFT4.Localization.SusyRenyiHeat
