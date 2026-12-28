import AdS5CFT4.Perturbative.ThermalReggeHeat

/-! Exact real heat-kernel ballistic scaling and
variational rate. For x=vτ in the real positive
heat-time specialization, the actual integral over
proper time τu, u≥1, has exponent
φ(u)=μ²u+v²/(4u). Its minimum occurs at the endpoint
u=1 for v≤2μ or at the genuine Yukawa saddle
u=v/(2μ) for v≥2μ. This is not an unjustified
extension of the diffusion-scale Fourier DCT. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalRegge
open Real Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

def exponent (m v u:ℝ):ℝ:=m^2*u+v^2/(4*u)
def minRate (m v:ℝ):ℝ:=if v≤2*m then m^2+v^2/4 else m*v
def optU (m v:ℝ):ℝ:=if v≤2*m then 1 else v/(2*m)

theorem minRate_nonneg {m v:ℝ}(M:0 < m)(V:0≤v):0≤minRate m v:=by
  unfold minRate
  split_ifs <;>positivity

theorem actual_rate_min {m v u:ℝ}(M:0 < m)(V:0≤v)(U:1≤u):
    minRate m v≤exponent m v u:=by
  unfold minRate exponent
  have P:0 < u:=lt_of_lt_of_le zero_lt_one U
  by_cases H:v≤2*m
  · rw [if_pos H]
    have W:v^2≤4*m^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr H) (show 0≤2*m+v by positivity)]
    have K:v^2/(4*u)≤m^2:=by
      apply (div_le_iff₀ (by positivity:0 < 4*u)).mpr
      nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr U)]
    have E:m^2*u+v^2/(4*u)-(m^2+v^2/4)=(u-1)*(m^2-v^2/(4*u)):=by
      field_simp [P.ne'];ring
    rw [←sub_nonneg,E]
    positivity
  · rw [if_neg H]
    have E:m^2*u+v^2/(4*u)-m*v=(2*m*u-v)^2/(4*u):=by field_simp [P.ne'];ring
    rw [←sub_nonneg,E]
    positivity

theorem optU_ge_one {m v:ℝ}(M:0 < m):1≤optU m v:=by
  unfold optU
  split_ifs with H
  · rfl
  · apply (le_div_iff₀ (by positivity:0 < 2*m)).mpr
    linarith

theorem actual_rate_attain {m v:ℝ}(M:0 < m)(V:0≤v):
    exponent m v (optU m v)=minRate m v:=by
  unfold exponent optU minRate
  split_ifs with H
  · ring
  · have P:0 < v:=by linarith
    field_simp [M.ne',P.ne'] <;>ring

def radialHeat(m T r:ℝ):ℝ:=
  ∫t in Ioi T,(Real.pi/t)^(3/2:ℝ)*Real.exp (-t*m^2-r^2/(4*t))
def laplaceDensity(m v T u:ℝ):ℝ:=u^(-3/2:ℝ)*Real.exp (-T*exponent m v u)
def laplaceIntegral(m v T:ℝ):ℝ:=∫u in Ioi 1,laplaceDensity m v T u

theorem actual_ballistic_heat_scale {T:ℝ}(H:0 < T)(m v:ℝ):
    radialHeat m T (v*T)=T*(Real.pi/T)^(3/2:ℝ)*laplaceIntegral m v T:=by
  have E:=integral_comp_mul_left_Ioi'
    (fun t:ℝ=>(Real.pi/t)^(3/2:ℝ)*Real.exp (-t*m^2-(v*T)^2/(4*t))) 1 H
  rw [mul_one,smul_eq_mul] at E
  unfold radialHeat laplaceIntegral
  rw [←E,mul_assoc]
  apply congrArg (fun z:ℝ=>T*z)
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u U
  have P:0 < u:=lt_trans zero_lt_one U
  rw [show Real.pi/(T*u)=(Real.pi/T)*u⁻¹ by field_simp [H.ne',P.ne'],
      Real.mul_rpow (by positivity) (inv_nonneg.mpr P.le),Real.inv_rpow P.le]
  unfold laplaceDensity exponent
  rw [show (-3/2:ℝ)= -(3/2:ℝ) by ring,Real.rpow_neg P.le]
  have R:-(T*u)*m^2-(v*T)^2/(4*(T*u))= -T*(m^2*u+v^2/(4*u)):=by
    field_simp [H.ne',P.ne'];ring
  rw [R]
  ring

theorem laplace_integrable {m v T:ℝ}(M:0 < m)(V:0≤v)(P:0 < T):
    IntegrableOn (laplaceDensity m v T) (Ioi 1):=by
  apply (integrableOn_Ioi_rpow_of_lt (a:=(-3/2:ℝ)) (by norm_num) (by norm_num:0<(1:ℝ))).mono'
    (by unfold laplaceDensity exponent;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u U
  have U1:1≤u:=U.le
  have K:= (minRate_nonneg M V).trans (actual_rate_min M V U1)
  unfold laplaceDensity
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.le) K))

theorem actual_ballistic_upper {m v T:ℝ}(M:0 < m)(V:0≤v)(P:0 < T):
    laplaceIntegral m v T≤2*Real.exp (-T*minRate m v):=by
  unfold laplaceIntegral
  have E:IntegrableOn (fun u:ℝ=>Real.exp (-T*minRate m v)*u^(-3/2:ℝ)) (Ioi 1):=
    (integrableOn_Ioi_rpow_of_lt (a:=(-3/2:ℝ)) (by norm_num) (by norm_num:0<(1:ℝ))).const_mul _
  have C:(∫u in Ioi (1:ℝ),Real.exp (-T*minRate m v)*u^(-3/2:ℝ))=
      2*Real.exp (-T*minRate m v):=by
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) (by norm_num:0<(1:ℝ))]
    norm_num
    <;>ring
  rw [←C]
  apply integral_mono_ae (laplace_integrable M V P) E
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u U
  unfold laplaceDensity
  rw [mul_comm (Real.exp (-T*minRate m v))]
  have U0:0 < u:=lt_trans zero_lt_one U
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have W:=actual_rate_min M V U.le
  nlinarith

#print axioms actual_rate_min
#print axioms actual_rate_attain
#print axioms actual_ballistic_heat_scale
#print axioms actual_ballistic_upper
end AdS5CFT4.Perturbative.ThermalRegge
