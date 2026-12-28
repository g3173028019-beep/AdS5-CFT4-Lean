import AdS5CFT4.Perturbative.SL2CoherentLog
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
/-! # Long noncompact periodic helical coherent texture

The actual j=1/2 site's geometric distribution is normalized and has
mean derivative charge t/(1−t)=u. Its finite circular pitch 2πk/J
induces the same bond, including the physical periodic seam. The long
chain coefficient is derived using true sinc and log difference
quotient limits, not a formal second-order series. This is a coherent
expectation at fixed mean charge, NOT a fixed-spin Bethe eigenstate.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2Coherent
open Real Filter Finset
open scoped Topology

theorem actual_charge_mean (t : ℝ) (ht : 0≤t) (h1 : t<1) :
    (∑' n : ℕ,(1-t)*t^n)=1 ∧
    (∑' n : ℕ,(1-t)*(n:ℝ)*t^n)=t/(1-t) := by
  have hn : 1-t≠0 := by linarith
  have hr : ‖t‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg ht] using h1
  constructor
  · rw [tsum_mul_left,tsum_geometric_of_lt_one ht h1];field_simp
  · simp_rw [mul_assoc]
    rw [tsum_mul_left,tsum_coe_mul_geometric_of_norm_lt_one hr]
    field_simp

def pitch (n : ℕ) (k : ℤ) : ℝ := 2*π*k/((n:ℝ)+1)

theorem phase_period (n : ℕ) (k : ℤ) :
    (phase (pitch n k))^(n+1)=1 := by
  unfold phase pitch
  rw [←Complex.exp_nat_mul]
  rw [show ((n+1:ℕ):ℂ)*((2*π*(k:ℝ)/((n:ℝ)+1):ℝ)*Complex.I)=
      (k:ℂ)*(2*(π:ℂ)*Complex.I) by
    push_cast
    have h : (n:ℂ)+1≠0 := by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
    field_simp [h],Complex.exp_intCast_mul,Complex.exp_two_pi_mul_I,one_zpow]

def scaledGauge (n : ℕ) (u : ℝ) (k : ℤ) : ℝ :=
  ((n:ℝ)+1)/(8*π^2)*
    (∑ j ∈ range (n+1),bondForm (u/(1+u)) (phase (pitch n k)))

def log1p (z : ℝ) := Real.log (1+z)
def strain (n : ℕ) (u : ℝ) (k : ℤ) : ℝ :=
  4*u*(1+u)*sin (π*k/((n:ℝ)+1))^2

theorem actual_chain (n : ℕ) (u : ℝ) (hu : 0≤u) (k : ℤ) :
    scaledGauge n u k=((n:ℝ)+1)^2/(8*π^2)*log1p (strain n u k) := by
  unfold scaledGauge
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,actual_circular_bond _ _ hu,pitch,log1p,strain]
  rw [show 2*π*(k:ℝ)/(n+1)/2=π*k/(n+1) by ring]
  push_cast
  ring

private theorem logSlope_cont : ContinuousAt (dslope log1p 0) 0 := by
  have D : HasDerivAt log1p 1 0 := by
    have A : HasDerivAt (fun x : ℝ=>1+x) 1 0 := (hasDerivAt_id (0:ℝ)).const_add 1
    unfold log1p
    convert A.log (by norm_num) using 1 <;> norm_num
  exact continuousAt_dslope_same.mpr D.differentiableAt

private theorem slope_zero : dslope log1p 0 0=1 := by
  rw [dslope_same]
  have D : HasDerivAt log1p 1 0 := by
    have A : HasDerivAt (fun x : ℝ=>1+x) 1 0 := (hasDerivAt_id (0:ℝ)).const_add 1
    unfold log1p
    convert A.log (by norm_num) using 1 <;> norm_num
  exact D.deriv

private theorem log_factor (z : ℝ) : z*dslope log1p 0 z=log1p z := by
  simpa [log1p,smul_eq_mul] using sub_smul_dslope log1p 0 z

theorem actual_gauge_limit (u : ℝ) (hu : 0≤u) (k : ℤ) :
    Tendsto (fun n=>scaledGauge n u k) atTop (𝓝 (u*(1+u)*(k:ℝ)^2/2)) := by
  have t : Tendsto (fun n : ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have a : Tendsto (fun n : ℕ=>π*k/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using t.const_mul (π*(k:ℝ))
  have b : Tendsto (fun n : ℕ=>Real.sin (π*k/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_sin.tendsto 0).comp a
  have s : Tendsto (fun n=>strain n u k) atTop (𝓝 0) := by
    simpa [strain] using (b.pow 2).const_mul (4*u*(1+u))
  have d : Tendsto (fun n=>dslope log1p 0 (strain n u k)) atTop (𝓝 1) := by
    have L := logSlope_cont.tendsto.comp s
    rw [slope_zero] at L
    exact L
  have v : Tendsto (fun n : ℕ=>sinc (π*k/((n:ℝ)+1))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_sinc.tendsto 0).comp a
  have E (n : ℕ) : ((n:ℝ)+1)^2/(8*π^2)*strain n u k=
      (u*(1+u)*(k:ℝ)^2/2)*sinc (π*k/((n:ℝ)+1))^2 := by
    have hs (z : ℝ) : z*sinc z=sin z := by
      by_cases hz : z=0
      · simp [hz]
      · rw [sinc_of_ne_zero hz];field_simp
    rw [strain,←hs]
    have hJ : (n:ℝ)+1≠0 := by positivity
    field_simp [Real.pi_ne_zero,hJ]
    ring
  have F (n : ℕ) : scaledGauge n u k=(u*(1+u)*(k:ℝ)^2/2)*sinc (π*k/((n:ℝ)+1))^2*
      dslope log1p 0 (strain n u k) := by
    rw [actual_chain n u hu k,←log_factor,←mul_assoc,E]
  simp_rw [F]
  simpa using (((v.pow 2).const_mul (u*(1+u)*(k:ℝ)^2/2)).mul d)

#print axioms actual_charge_mean
#print axioms phase_period
#print axioms actual_gauge_limit
end AdS5CFT4.Perturbative.SL2Coherent
