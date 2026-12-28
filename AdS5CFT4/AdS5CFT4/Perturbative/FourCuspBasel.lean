import AdS5CFT4.Perturbative.FourCuspWilsonUncut
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.NumberTheory.ZetaValues

/-! # Positive Bose and logarithmic periods for the two square observables

Both integrals have positive mode expansions, giving a rigorously integrable
sum from the Basel series itself. This transfers a common elementary period,
not any Wilson/string normalization, between the two regulators. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Basel
open Real Set MeasureTheory Filter
set_option linter.unusedSimpArgs false
def k (n : ℕ) : ℝ := n+1
def bose (t : ℝ) := t/(exp t-1)
def height (t : ℝ) := -log (1-exp (-t))
theorem k_pos (n : ℕ) : 0<k n:=by unfold k;positivity
theorem basel : HasSum (fun n=>1/k n^2) (π^2/6) :=by
  simpa [k] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

theorem nonzero_integrable {f : ℝ→ℝ} {s : Set ℝ} {a : ℝ} (I : (∫ x in s,f x)=a) (A : a≠0) :
    IntegrableOn f s:=by
  by_contra h
  exact A (I.symm.trans (integral_undef h))

theorem series_readout (F : ℕ→ℝ→ℝ) (g : ℝ→ℝ)
    (N : ∀ n x,0<x→0≤F n x)
    (I : ∀ n,(∫x in Ioi (0:ℝ),F n x)=1/k n^2)
    (H : ∀ x,0<x→HasSum (fun n=>F n x) (g x)) :
    (∫ x in Ioi (0:ℝ),g x)=π^2/6 :=by
  have A n : IntegrableOn (F n) (Ioi (0:ℝ)):=nonzero_integrable (I n) (by have:=k_pos n;positivity)
  have J n : (∫ x in Ioi (0:ℝ),‖F n x‖)=1/k n^2:=by
    rw [←I n];exact setIntegral_congr_fun measurableSet_Ioi (fun x X=>Real.norm_of_nonneg (N n x X))
  calc
    _=∫x in Ioi (0:ℝ),∑'n,F n x:=setIntegral_congr_fun measurableSet_Ioi (fun x X=>(H x X).tsum_eq.symm)
    _=∑'n,∫x in Ioi (0:ℝ),F n x:=(integral_tsum_of_summable_integral_norm A (by simpa only [J] using basel.summable)).symm
    _=π^2/6:=by simpa only [I] using basel.tsum_eq

theorem exp_mode (n : ℕ) (t : ℝ) : exp (-k n*t)=exp (-t)^(n+1):=by
  rw [←Real.exp_natCast_mul];congr 1;unfold k;push_cast;ring

theorem height_period : (∫t in Ioi (0:ℝ),height t)=π^2/6 :=by
  apply series_readout (fun n t=>exp (-k n*t)/k n)
  · intro n t _;exact div_nonneg (exp_pos _).le (k_pos _).le
  · intro n;rw [integral_div,integral_exp_mul_Ioi (by linarith [k_pos n]) 0]
    simp;ring
  · intro x X
    have H:=Real.hasSum_pow_div_log_of_abs_lt_one (x:=exp (-x)) (by rw [abs_of_pos (exp_pos _),Real.exp_lt_one_iff];linarith)
    simp_rw [exp_mode];exact H

theorem bose_period : (∫t in Ioi (0:ℝ),bose t)=π^2/6:=by
  apply series_readout (fun n t=>t*exp (-k n*t))
  · intro n t X;positivity
  · intro n
    have I:=integral_rpow_mul_exp_neg_mul_rpow (p:=1) (q:=1) (by norm_num) (by norm_num) (k_pos n)
    norm_num [Real.rpow_neg (k_pos n).le] at I
    simpa [one_div] using I
  · intro x X
    let q:=exp (-x)
    have Q0 : 0<q:=exp_pos _
    have Q1 : q<1:=Real.exp_lt_one_iff.mpr (by linarith)
    have E:=((hasSum_geometric_of_lt_one Q0.le Q1).mul_left q).mul_left x
    have F : (fun n : ℕ=>x*(q*q^n))=(fun n=>x*exp (-k n*x)):=by
      funext n;rw [exp_mode,pow_succ];dsimp [q];ring
    rw [F] at E
    have Z : x*(q*(1-q)⁻¹)=bose x:=by
      have U : exp x-1≠0:=sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr X))
      unfold q bose;rw [exp_neg];field_simp [(exp_pos x).ne',U]
    rwa [Z] at E

#print axioms bose_period
#print axioms height_period
end AdS5CFT4.Perturbative.FourCusp.Basel
