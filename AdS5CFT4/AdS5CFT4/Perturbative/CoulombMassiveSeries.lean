import AdS5CFT4.Perturbative.CoulombMassiveQuadratic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The entire massive one-loop box series inside the subthreshold domain

The denominator's series is a genuinely integrable termwise expansion:
each n-th weighted parameter integral has absolute norm bounded by the
(n+1)rho^n geometric derivative series times the actual simplex mass.
All on-shell derivative coefficients of this single one-loop graph
can thus be read from its finite beta moments on this domain.
No continuation across threshold, additional loop amplitude, or full
quantum effective-action completeness follows.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombMassive
open Real Set MeasureTheory Finset
open scoped BigOperators

def seriesTerm (M s t : ℝ) (n : ℕ) (z : Cube) :=
  (n+1:ℝ)/M^2*weight z*(delta s t z/M)^n

def termBound (M s t : ℝ) (n : ℕ) :=
  (n+1:ℝ)/M^2*rho M s t^n

theorem term_bound {M s t : ℝ} (hM : 0<M) (n : ℕ) {z : Cube} (hz : z∈boxRegion) :
    ‖seriesTerm M s t n z‖≤termBound M s t n*weight z := by
  have W := weight_nonneg hz
  have R := rho_nonneg (s:=s) (t:=t) hM
  have H := pow_le_pow_left₀ (abs_nonneg _) (delta_bound (s:=s) (t:=t) hM hz) n
  rw [Real.norm_eq_abs,seriesTerm,abs_mul,abs_mul,abs_of_nonneg W,
    abs_of_nonneg (by positivity : 0≤(n+1:ℝ)/M^2),abs_pow]
  calc
    _ ≤ (n+1:ℝ)/M^2*weight z*(rho M s t)^n :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by unfold termBound;ring

theorem term_L1 {M s t : ℝ} (hM : 0<M) (n : ℕ) :
    Integrable (seriesTerm M s t n) cubeMeasure := by
  apply (weight_L1.const_mul (termBound M s t n)).mono'
  · have H : Measurable (seriesTerm M s t n) := by
      unfold seriesTerm weight delta U V
      fun_prop
    exact H.aestronglyMeasurable
  · exact region_ae.mono (fun _ hz=>term_bound hM n hz)

theorem absolute_terms {M s t : ℝ} (hM : 0<M) (hr : rho M s t<1) :
    Summable (fun n : ℕ=>∫ z,‖seriesTerm M s t n z‖ ∂cubeMeasure) := by
  have R : 0≤rho M s t:=rho_nonneg hM
  have A := (hasSum_choose_mul_geometric_of_norm_lt_one 1
    (r:=rho M s t) (by simpa [Real.norm_eq_abs,abs_of_nonneg R] using hr)).summable
  have B : Summable (fun n : ℕ=>termBound M s t n/6) := by
    apply (A.mul_left (1/M^2/6)).congr
    intro n
    simp [termBound,Nat.choose_one_right]
    ring
  apply Summable.of_nonneg_of_le (fun n=>integral_nonneg (fun z=>norm_nonneg _)) _ B
  intro n
  have H := integral_mono_ae (term_L1 (s:=s) (t:=t) hM n).norm
    (weight_L1.const_mul (termBound M s t n))
    (region_ae.mono (fun z hz=>term_bound (s:=s) (t:=t) hM n hz))
  rwa [integral_const_mul,weight_mass,show termBound M s t n*(1/6)=termBound M s t n/6 by ring] at H

theorem density_hasSum {M s t : ℝ} (hM : 0<M) (hr : rho M s t<1) {z : Cube} (hz : z∈boxRegion) :
    HasSum (fun n=>seriesTerm M s t n z) (boxDensity M s t z) := by
  let v:=delta s t z/M
  have V : ‖v‖<1 := by rw [Real.norm_eq_abs];exact (delta_bound hM hz).trans_lt hr
  have H := (hasSum_choose_mul_geometric_of_norm_lt_one 1 V).mul_left (weight z/M^2)
  convert H using 1
  · ext n
    simp [v,seriesTerm,Nat.choose_one_right]
    ring
  · rw [boxDensity,show den M s t z=M*(1-v) by unfold den v;field_simp <;>ring]
    field_simp <;>ring

theorem actual_series {M s t : ℝ} (hM : 0<M) (hr : rho M s t<1) :
    HasSum (fun n=>∫ z,seriesTerm M s t n z ∂cubeMeasure) (boxIntegral M s t) := by
  have H := hasSum_integral_of_summable_integral_norm
    (fun n=>term_L1 (s:=s) (t:=t) hM n) (absolute_terms hM hr)
  convert H using 1
  unfold boxIntegral
  apply integral_congr_ae
  exact region_ae.mono (fun _ hz=>(density_hasSum hM hr hz).tsum_eq.symm)

def binomCoeff (M s t : ℝ) (n k : ℕ) :=
  (n+1:ℝ)/M^(n+2)*(n.choose k:ℝ)*s^k*t^(n-k)

theorem term_binomial {M : ℝ} (hM : 0<M) (s t : ℝ) (n : ℕ) (z : Cube) :
    seriesTerm M s t n z =
      ∑ k∈range (n+1),binomCoeff M s t n k*monom k (n-k) z := by
  calc
    _ = (n+1:ℝ)/M^(n+2)*weight z*(s*U z+t*V z)^n := by
      unfold seriesTerm delta
      rw [div_pow,pow_add]
      field_simp <;>ring
    _ = _ := by
      rw [add_pow,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      unfold binomCoeff monom
      simp only [mul_pow]
      ring

theorem exact_series_coefficient {M : ℝ} (hM : 0<M) (s t : ℝ) (n : ℕ) :
    (∫ z,seriesTerm M s t n z ∂cubeMeasure)=
      ∑ k∈range (n+1),binomCoeff M s t n k *
        ((k.factorial:ℝ)^2*((n-k).factorial:ℝ)^2)/(2*n+3).factorial := by
  simp_rw [term_binomial hM]
  rw [integral_finsetSum _ (fun k _=>(monom_L1 k (n-k)).const_mul (binomCoeff M s t n k))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_const_mul]; unfold monom; rw [cube_moment]
  have K : k≤n := by have B := Finset.mem_range.mp hk; omega
  rw [show 2*k+2*(n-k)+3=2*n+3 by omega]
  ring

#print axioms exact_series_coefficient
#print axioms actual_series
end AdS5CFT4.Perturbative.CoulombMassive
