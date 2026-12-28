import AdS5CFT4.Gauge.ShearPlaneCFT
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
/-! Independent zero-spatial-momentum vacuum shear spectral coefficient.
Integrate the actually projected CFT tensor over the remaining spatial
coordinate, then evaluate the Laplace transform of the ω⁴ measure.
This fixes its normalization without using a black-brane correlator. -/
noncomputable section
namespace AdS5CFT4.Gauge.FreeThermal
open Real Set Filter MeasureTheory
open scoped Topology
def radialWeight (m:ℕ) (x:ℝ):ℝ:=((1+x^2)^m)⁻¹
def radialWork (m:ℕ) (x:ℝ):ℝ:=x/(1+x^2)^m
theorem weight_integrable {m:ℕ} (h:1≤m):Integrable (radialWeight m):=by
  have M:Measurable (radialWeight m):=by unfold radialWeight;fun_prop
  apply integrable_inv_one_add_sq.mono' M.aestronglyMeasurable
  filter_upwards with x
  unfold radialWeight;rw [Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤((1+x^2)^m)⁻¹)]
  exact inv_anti₀ (by positivity) (by
    have E:=pow_le_pow_right₀ (show 1≤1+x^2 by nlinarith [sq_nonneg x]) h
    simpa only [pow_one] using E)
theorem radialWork_d (m:ℕ) (x:ℝ):
    HasDerivAt (radialWork m) (2*(m:ℝ)*radialWeight (m+1) x-(2*(m:ℝ)-1)*radialWeight m x) x:=by
  have A:HasDerivAt (fun t:ℝ=>1+t^2) (2*x) x:=by
    simpa using ((hasDerivAt_pow 2 x).const_add 1)
  have b:0<1+x^2:=by positivity
  apply ((hasDerivAt_id' x).div (A.pow m) (pow_ne_zero _ b.ne')).congr_deriv
  unfold radialWeight
  cases m with
  | zero => norm_num
  | succ n =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,pow_succ]
    field_simp [b.ne'] <;>ring
theorem radialWork_atTop {m:ℕ} (h:1≤m):Tendsto (radialWork m) atTop (𝓝 0):=by
  apply squeeze_zero_norm' _ (tendsto_inv_atTop_zero (𝕜:=ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x X
  have p:0<x:=zero_lt_one.trans_le X
  unfold radialWork;rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity :0<(1+x^2)^m)).mpr
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ p).mpr
  have E:=pow_le_pow_right₀ (show 1≤1+x^2 by nlinarith [sq_nonneg x]) h
  simp only [pow_one] at E
  linarith
theorem radialWork_atBot {m:ℕ} (h:1≤m):Tendsto (radialWork m) atBot (𝓝 0):=by
  have E:=((radialWork_atTop h).comp tendsto_neg_atBot_atTop).neg
  simp only [neg_zero] at E
  apply E.congr;intro x;unfold radialWork;simp [neg_div]
theorem integral_recur {m:ℕ} (h:1≤m):
    2*(m:ℝ)*(∫x,radialWeight (m+1) x)=(2*(m:ℝ)-1)*(∫x,radialWeight m x):=by
  have I1:Integrable (radialWeight (m+1)):=weight_integrable (by omega)
  have I2:=weight_integrable h
  have D:=integral_of_hasDerivAt_of_tendsto (radialWork_d m) ((I1.const_mul (2*(m:ℝ))).sub (I2.const_mul (2*(m:ℝ)-1))) (radialWork_atBot h) (radialWork_atTop h)
  rw [integral_sub (I1.const_mul _) (I2.const_mul _),integral_const_mul,integral_const_mul,sub_self] at D
  exact sub_eq_zero.mp D
theorem weight3_mass:(∫ x,radialWeight 3 x)=3*π/8:=by
  have A:(∫x,radialWeight 1 x)=π:=by simpa [radialWeight] using integral_univ_inv_one_add_sq
  have B:=integral_recur (m:=1) (by norm_num)
  have C:=integral_recur (m:=2) (by norm_num)
  norm_num at B C
  linarith
theorem scaled_mass {τ:ℝ} (h:0<τ):(∫u,1/(τ^2+u^2)^3)=3*π/(8*τ^5):=by
  have A:=Measure.integral_comp_mul_left (radialWeight 3) (1/τ)
  have E:(fun u:ℝ=>1/(τ^2+u^2)^3)=fun u=>1/τ^6*radialWeight 3 (1/τ*u):=by
    funext u;unfold radialWeight
    field_simp [h.ne',show τ^2+u^2≠0 by positivity] <;>ring
  rw [E,integral_const_mul,A,weight3_mass]
  simp [abs_of_pos h,smul_eq_mul]
  field_simp [h.ne'] <;>ring
def zeroSpatial (C τ:ℝ):ℝ:=
  ∫u:ℝ,∫ p:ℝ×ℝ,AdS5CFT4.Gauge.TT.stressKernel C (ShearPlane.position τ u p) 1 2 1 2
theorem zeroSpatial_value (C:ℝ) {τ:ℝ} (h:0<τ):
    zeroSpatial C τ=3*C*π^2/(80*τ^5):=by
  unfold zeroSpatial
  have H(u:ℝ):(∫p:ℝ×ℝ,AdS5CFT4.Gauge.TT.stressKernel C (ShearPlane.position τ u p) 1 2 1 2)=C*π/(10*(τ^2+u^2)^3):=ShearPlane.projected_CFT C τ u (by positivity)
  simp_rw [H]
  have E:(fun u:ℝ=>C*π/(10*(τ^2+u^2)^3))=fun u=>C*π/10*(1/(τ^2+u^2)^3):=by funext u;field_simp [show τ^2+u^2≠0 by positivity] <;>ring
  rw [E,integral_const_mul,scaled_mass h];ring
def vacuumSpectral (C Ω:ℝ):ℝ:=C*π^3*Ω^4/640
theorem vacuum_laplace (C:ℝ) {τ:ℝ} (h:0<τ):
    (1/π)*(∫Ω in Ioi (0:ℝ),vacuumSpectral C Ω*Real.exp (-τ*Ω))=zeroSpatial C τ:=by
  have A:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=5) (r:=τ) (by norm_num) h
  norm_num [Real.Gamma_nat_eq_factorial] at A
  unfold vacuumSpectral
  have E:(fun Ω:ℝ=>C*π^3*Ω^4/640*Real.exp (-τ*Ω))=(fun Ω=>C*π^3/640*(Ω^4*Real.exp (-τ*Ω))):=by funext Ω;ring
  have A':(∫Ω in Ioi (0:ℝ),Ω^4*Real.exp (-τ*Ω))=(τ^5)⁻¹*24:=by
    calc _=(∫Ω in Ioi (0:ℝ),Ω^4*Real.exp (-(τ*Ω))):=by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro Ω p
          change Ω^4*Real.exp (-τ*Ω)=Ω^4*Real.exp (-(τ*Ω))
          rw [show -τ*Ω=-(τ*Ω) by ring]
      _=_:=A
  rw [E,integral_const_mul,A',zeroSpatial_value C h]
  field_simp [pi_ne_zero,h.ne'] <;>ring
#print axioms weight3_mass
#print axioms vacuum_laplace
end AdS5CFT4.Gauge.FreeThermal

