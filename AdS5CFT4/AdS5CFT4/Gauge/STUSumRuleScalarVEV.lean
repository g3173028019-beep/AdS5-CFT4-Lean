import AdS5CFT4.Gauge.STUSumRuleExactFGBinding
import AdS5CFT4.Gauge.STUSumRuleCoefficient
/-! Actual rank-two STU scalar normalizable coefficients (log X_i)
in the exact physical FG coordinate. The charge anisotropy in
the finite subtraction is the norm square of these scalar
amplitudes, not an independent diagonal metric artifact. This
does not assert the full interacting CFT OPE coefficient of the
double-trace operator, which remains a dictionary input. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUSumRule
open Real Filter Set AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.RenyiDisplacement
open scoped Topology BigOperators
def logScalar(Q:Charge)(u:ℝ)(i:Fin 3):ℝ:=log (Harm Q u)/3-log (1+Q i*u)
def amplitude(Q:Charge)(i:Fin 3):ℝ:=S1 Q/3-Q i
theorem actual_log_binding {Q:Charge}{z:ℝ}(zp:0<z)(qp:∀i,0≤Q i)(i:Fin 3):
    lX Q i z⁻¹=logScalar Q (z^2) i:=by
  have P:=actual_Harm_pos zp qp
  have E:B Q z⁻¹ i=(1+Q i*z^2)/z^2:=by unfold B;field_simp [zp.ne'] <;>ring
  unfold lX logScalar
  rw [actual_Harm_P zp,E,log_div P.ne' (pow_ne_zero _ zp.ne'),log_div (by positivity [qp i]) (pow_ne_zero _ zp.ne'),log_pow,log_pow]
  ring
theorem actual_scalar_jet(Q:Charge)(i:Fin 3):
    HasDerivAt (fun u=>logScalar Q u i) (amplitude Q i) 0:=by
  have H:=Harm_old_jet Q
  unfold logScalar amplitude
  have A:HasDerivAt (fun u=>log (Harm Q u)/3) (S1 Q/3) 0:=by
    simpa [H.value] using ((H.first.log (by rw [H.value];norm_num)).div_const 3)
  have B:=(((hasDerivAt_id' (0:ℝ)).const_mul (Q i)).const_add 1).log (by norm_num)
  convert A.fun_sub B using 1 <;>norm_num
theorem actual_scalar_UV(Q:Charge)(M:ℝ)(i:Fin 3):
    Tendsto (fun u=>logScalar Q u i/coordFG Q M u) (𝓝[>] (0:ℝ)) (𝓝 (amplitude Q i)):=by
  have S: Tendsto (fun u=>logScalar Q u i/u) (𝓝[>] (0:ℝ)) (𝓝 (amplitude Q i)):=by
    simpa [logScalar,Harm,smul_eq_mul,div_eq_mul_inv,mul_comm] using (actual_scalar_jet Q i).tendsto_slope_zero_right
  have C:Tendsto (scaleFG Q M) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa [(scaleFG_jet Q M).value] using (scaleFG_jet Q M).first.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have T:=S.div C one_ne_zero
  simp only [div_one] at T
  apply T.congr'
  filter_upwards with u
  unfold coordFG
  simp only [Pi.div_apply]
  ring
theorem actual_tracezero(Q:Charge):∑i:Fin 3,amplitude Q i=0:=by
  unfold amplitude S1
  norm_num [Fin.sum_univ_three]
  ring
theorem actual_scalar_norm(Q:Charge):∑i:Fin 3,amplitude Q i^2=spread Q/3:=by
  unfold amplitude S1 spread
  norm_num [Fin.sum_univ_three]
  ring
theorem correction_is_scalar_norm(Q:Charge)(M:ℝ):
    finiteUV Q M-6*M/5= -(∑i:Fin 3,amplitude Q i^2)/5:=by
  rw [exact_finite_UV,actual_scalar_norm]
  ring
#print axioms actual_log_binding
#print axioms actual_scalar_UV
#print axioms correction_is_scalar_norm
end AdS5CFT4.Gauge.STUSumRule
