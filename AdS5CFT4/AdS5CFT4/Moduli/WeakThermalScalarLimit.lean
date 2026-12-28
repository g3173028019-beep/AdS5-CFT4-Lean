import AdS5CFT4.Moduli.WeakThermalScalarJet

/-! Actual right derivative of the original massive W thermal pressure
at m²=0. Integrability of the massless logs and domination of all
positive mass-squared difference quotients are separately proved,
so this is not a formal Taylor expansion at the Bose singularity. -/
noncomputable section
namespace AdS5CFT4.Moduli.WeakThermal
open Real MeasureTheory Set Filter
open scoped Topology

theorem pressureIntegrand_bound {k z p:ℝ}(kp:0<k)(zp:0≤z)(pp:0<p):
    0≤pressureIntegrand k z p ∧
    pressureIntegrand k z p≤16*(bose1 k p+Black.Gas.bose k p):=by
  obtain ⟨qp,qlt,Q⟩:=q_bounds kp zp pp
  let v:=q k z p
  have h0:0<v:=qp
  have h1:v<1:=qlt
  have B0:0≤ -log (1-v):=neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))
  have F0:0≤log (1+v):=log_nonneg (by linarith)
  have B:-log (1-v)≤occB v:=by
    have H:=log_le_sub_one_of_pos (inv_pos.2 (sub_pos.mpr h1))
    rw [log_inv] at H
    have E:(1-v)⁻¹-1=occB v:=by unfold occB; field_simp [show 1-v≠0 by linarith];ring
    linarith
  have F:log (1+v)≤occB v:=by
    have H:log (1+v)≤v:=by linarith [log_le_sub_one_of_pos (show 0<1+v by positivity)]
    exact H.trans ((le_div_iff₀ (sub_pos.mpr h1)).mpr (by nlinarith [sq_nonneg v]))
  have Q1:exp (-k*p)<1:=exp_lt_one_iff.mpr (by nlinarith [mul_pos kp pp])
  have M:=occB_mono h0.le Q Q1
  obtain ⟨W,_⟩:=occupation_identity kp pp
  have P:p≤1+p^2:=by nlinarith [sq_nonneg (p-1/2)]
  have W0:0≤bose1 k p:=div_nonneg pp.le (sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg kp.le pp.le)))
  have E:p^2*occB (exp (-k*p))=p*bose1 k p:=by rw [pow_two,mul_assoc,W]
  have U:p*bose1 k p≤bose1 k p+Black.Gas.bose k p:=by
    have T:=mul_le_mul_of_nonneg_right P W0
    unfold bose1 at T
    unfold bose1 Black.Gas.bose
    convert T using 1 <;>ring
  unfold pressureIntegrand
  change 0≤p^2*(8*(-log (1-v))+8*log (1+v)) ∧ _
  refine ⟨by positivity,?_⟩
  calc
    _≤p^2*(16*occB v):=mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _≤p^2*(16*occB (exp (-k*p))):=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left M (by norm_num)) (sq_nonneg _)
    _=16*(p*bose1 k p):=by rw [←E];ring
    _≤_:=mul_le_mul_of_nonneg_left U (by norm_num)

theorem pressure_int {k z:ℝ}(kp:0<k)(zp:0≤z):
    IntegrableOn (pressureIntegrand k z) (Ioi 0):=by
  have H:=((bose1_int kp).add (Black.Gas.bose_integrable kp)).const_mul (16:ℝ)
  have M:Measurable (pressureIntegrand k z):=by unfold pressureIntegrand q E;fun_prop
  apply H.mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  obtain ⟨a,b⟩:=pressureIntegrand_bound kp zp hp
  rw [Real.norm_eq_abs,abs_of_nonneg a]
  exact b

def differenceQuotient(k z p:ℝ):ℝ:=
    (pressureIntegrand k z p-pressureIntegrand k 0 p)/z

theorem quotient_bound {k z p:ℝ}(kp:0<k)(zp:0<z)(pp:0<p):
    ‖differenceQuotient k z p‖≤4*k*(bose1 k p+fermi1 k p):=by
  have C:ContinuousOn (fun w:ℝ=>pressureIntegrand k w p) (Icc 0 z):=by
    intro w hw
    exact (actual_integrand_jet kp hw.1 pp).continuousAt.continuousWithinAt
  have D:DifferentiableOn ℝ (fun w:ℝ=>pressureIntegrand k w p) (Ioo 0 z):=by
    intro w hw
    exact (actual_integrand_jet kp hw.1.le pp).differentiableAt.differentiableWithinAt
  obtain ⟨w,hw,H⟩:=exists_deriv_eq_slope (fun w=>pressureIntegrand k w p) zp C D
  rw [(actual_integrand_jet kp hw.1.le pp).deriv,sub_zero] at H
  rw [differenceQuotient,←H,Real.norm_eq_abs]
  exact (slope_dominates kp hw.1.le pp).2

theorem quotient_limit {k p:ℝ}(kp:0<k)(pp:0<p):
    Tendsto (fun z=>differenceQuotient k z p) (𝓝[>]0)
      (𝓝 (-4*k*(bose1 k p+fermi1 k p))) :=by
  rw [←slope_zero kp pp]
  have H:=(actual_integrand_jet kp (by norm_num:0≤(0:ℝ)) pp).tendsto_slope_zero_right
  simpa [differenceQuotient,div_eq_mul_inv,mul_comm] using H

theorem actual_pressure_derivative {k:ℝ}(kp:0<k):
    Tendsto (fun z=>(pressure k z-pressure k 0)/z) (𝓝[>]0)
      (𝓝 (-1/(2*k^2))) :=by
  have H:Tendsto (fun z=>∫p in Ioi (0:ℝ),differenceQuotient k z p) (𝓝[>]0)
      (𝓝 (∫p in Ioi (0:ℝ), -4*k*(bose1 k p+fermi1 k p))) :=by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun p=>4*k*(bose1 k p+fermi1 k p))
    · apply Eventually.of_forall
      intro z
      have M:Measurable (differenceQuotient k z):=by
        unfold differenceQuotient pressureIntegrand q E;fun_prop
      exact M.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with z hz
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with p hp
      exact quotient_bound kp hz hp
    · exact ((bose1_int kp).add (fermi1_int kp)).const_mul _
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with p hp
      exact quotient_limit kp hp
  rw [integral_const_mul,combined_first_moment kp] at H
  have L:=H.const_mul (1/(2*π^2*k))
  have E:1/(2*π^2*k)*(-4*k*(π^2/(4*k^2)))= -1/(2*k^2):=by
    field_simp [kp.ne',pi_ne_zero] <;>ring
  rw [E] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have zp:0<z:=hz
  unfold pressure differenceQuotient
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const,integral_sub (pressure_int kp zp.le) (pressure_int kp (by norm_num))]
  ring

#print axioms pressure_int
#print axioms actual_pressure_derivative
end AdS5CFT4.Moduli.WeakThermal
