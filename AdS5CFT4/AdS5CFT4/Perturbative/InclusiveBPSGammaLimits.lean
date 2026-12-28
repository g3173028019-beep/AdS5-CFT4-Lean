import AdS5CFT4.Perturbative.InclusiveBPSGammaJet

/-! # True punctured-neighborhood Gamma and exponential jets

The error estimate in the preceding leaf is uniform for a real interval,
so all rescaled arguments k*a have the checked quadratic limit. The
exponential jet is recovered from a genuine analytic remainder bound
with no division by a possibly vanishing logarithm.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.InclusiveBPS
open Real Filter Set
open scoped Topology
open AdS5CFT4.Localization.IIBR4Constant (zeta)

abbrev punct : Filter ℝ := 𝓝[≠] (0:ℝ)

theorem id_lim : Tendsto (fun a : ℝ=>a) punct (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem scaled_reg (k : ℝ) :
    Tendsto (fun a=>logReg (k*a)/a^2) punct (𝓝 ((π^2/12)*k^2)) := by
  have A : Tendsto (fun a=>|k*a|) punct (𝓝 0) := by
    simpa using (id_lim.const_mul k).abs
  have B : ∀ᶠ a in punct, |k*a|<1/2 := A.eventually_lt_const (by norm_num)
  have E : ∀ᶠ a in punct,
      |logReg (k*a)/a^2-(π^2/12)*k^2|≤(2*|k|^3*zeta 3)*|a| := by
    filter_upwards [B,self_mem_nhdsWithin] with a ha ha0
    have h0 : a≠0 := ha0
    have D : 0<a^2 := sq_pos_of_ne_zero h0
    have T := log_gamma_quadratic ha.le
    rw [show logReg (k*a)/a^2-π^2/12*k^2=
      (logReg (k*a)-π^2/12*(k*a)^2)/a^2 by field_simp <;>ring,
      abs_div,abs_of_pos D]
    apply (div_le_iff₀ D).mpr
    simp only [abs_mul,mul_pow] at T
    have H : |a|^3=|a| * a^2 := by rw [pow_succ',sq_abs]
    rw [H] at T
    convert T using 1 <;>ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  have H := id_lim.abs.const_mul (2*|k|^3*zeta 3)
  simp only [abs_zero,mul_zero] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall (fun a=>abs_nonneg _)) E

theorem exp_quadratic (L : ℝ→ℝ) (c : ℝ)
    (T : Tendsto (fun a=>L a/a^2) punct (𝓝 c)) :
    Tendsto (fun a=>(exp (L a)-1)/a^2) punct (𝓝 c) := by
  have Z:=id_lim.pow 2
  have Z0 : Tendsto (fun a:ℝ=>a^2) punct (𝓝 0) := by simpa using Z
  have Q:=T.mul Z0
  simp only [mul_zero] at Q
  have L0 : Tendsto L punct (𝓝 0) := by
    apply Q.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    have h0 : a≠0:=ha

    field_simp
  have B : ∀ᶠ a in punct, |L a|<1 := L0.abs.eventually_lt_const (by norm_num)
  have W:=T.mul L0
  simp only [mul_zero] at W
  have R : Tendsto (fun a=>(exp (L a)-1-L a)/a^2) punct (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds W
      (Eventually.of_forall (fun a=>abs_nonneg _))
    filter_upwards [B,self_mem_nhdsWithin] with a ha ha0
    have h0 : a≠0:=ha0
    have D : 0<a^2:=sq_pos_of_ne_zero h0
    rw [abs_div,abs_of_pos D,show L a/a^2*L a=(L a)^2/a^2 by ring]
    exact div_le_div_of_nonneg_right (Real.abs_exp_sub_one_sub_id_le ha.le) D.le
  have H:=R.add T
  simp only [zero_add] at H
  apply H.congr'
  exact Eventually.of_forall (fun a=>by ring)

#print axioms scaled_reg
#print axioms exp_quadratic
end AdS5CFT4.Perturbative.InclusiveBPS
