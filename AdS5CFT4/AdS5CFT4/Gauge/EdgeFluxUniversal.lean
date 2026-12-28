import AdS5CFT4.Gauge.EdgeHeatAsymptotic
import AdS5CFT4.Gauge.EdgeFluxMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Proper-time regulator of the inverse-sign scalar determinant
of electric flux modes. The nonzero-mode heat trace has constant
-2/3, but the Gauss-law flux-lattice prefactor supplies the missing
log δ, δ=UV length/R. Thus the actual edge logarithm is -1/3
times log(R/UV), not +2/3 from dropping the total-flux Jacobian.
Use the specified compact U(1) measure and common local counterterm
subtraction; not a claim about arbitrary interacting gauge entanglement. -/
noncomputable section
namespace AdS5CFT4.Gauge.EdgeHeat
open Real Set Filter MeasureTheory
open scoped Topology Interval

def rem(t:ℝ):ℝ:=(nonzeroTrace t-1/t+2/3)/t
def edgeDet(δ:ℝ):ℝ:= -(1/2)*(∫t in δ^2..1,(nonzeroTrace t-1/t)/t)
def edgeFull(δ:ℝ):ℝ:=edgeDet δ+log δ
def cap:ℝ:=2*boundConst*exp (1/4)

theorem actual_nonzero_relation {t:ℝ}(ht:0<t):1+nonzeroTrace t=trace t:=by
  have H:=(trace_summable_bound ht).1.sum_add_tsum_nat_add 1
  simpa [trace,nonzeroTrace,Finset.sum_range_succ,term,eig,half] using H
theorem actual_nonzero_continuous {a:ℝ}(ha:0<a):
    ContinuousOn nonzeroTrace (Icc a 1):=by
  unfold nonzeroTrace
  apply continuousOn_tsum (u:=fun n=>term a (n+1))
  · intro n
    have C:Continuous (fun t=>term t (n+1)):=by unfold term;fun_prop
    exact C.continuousOn
  · exact (summable_nat_add_iff 1).mpr (trace_summable_bound ha).1
  · intro n t ht
    rw [Real.norm_eq_abs,abs_of_pos (term_positive _ _)]
    unfold term
    apply mul_le_mul_of_nonneg_left _ (by have :=half_pos (n+1);positivity)
    apply exp_le_exp.mpr
    have J:=mul_le_mul_of_nonneg_right ht.1 (eig_nonneg (n+1))
    linarith
theorem actual_rem_integrable {δ:ℝ}(hδ:0<δ)(h1:δ<1):
    IntervalIntegrable rem volume (δ^2) 1:=by
  have D:0<δ^2:=sq_pos_of_pos hδ
  have E:δ^2≤1:=by nlinarith
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le E]
  have C:ContinuousOn (fun t:ℝ=>1/t) (Icc (δ^2) 1):=
    continuousOn_const.div continuous_id.continuousOn (fun t ht=>(D.trans_le ht.1).ne')
  have N:=actual_nonzero_continuous D
  unfold rem
  exact ((N.sub C).add continuousOn_const).div continuous_id.continuousOn
     (fun t ht=>(D.trans_le ht.1).ne')

theorem actual_rem_bound {t:ℝ}(ht:0<t)(ht1:t≤1):|rem t|≤cap:=by
  unfold rem
  have E:nonzeroTrace t-1/t+2/3=trace t-1/t-1/3:=by
    have H:=actual_nonzero_relation ht;linarith
  rw [E,abs_div,abs_of_pos ht]
  apply (div_le_iff₀ ht).mpr
  have H:=actual_trace_error ht ht1
  have e:exp (t/4)≤exp (1/4):=exp_le_exp.mpr (by linarith)
  have P:0≤2*boundConst*t:=by unfold boundConst;positivity
  exact H.trans (by
    unfold cap
    have A:=mul_le_mul_of_nonneg_left e P
    nlinarith only [A])

theorem integrated_rem_bound {δ:ℝ}(hδ:0<δ)(h1:δ<1):
    |∫ t in δ^2..1,rem t|≤cap:=by
  have D:δ^2≤1:=by nlinarith
  have B:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=δ^2) (b:=1) (C:=cap) (f:=rem) (fun t ht=>by
      rw [uIoc_of_le D] at ht
      rw [Real.norm_eq_abs];exact actual_rem_bound ((sq_pos_of_pos hδ).trans ht.1) ht.2)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr D)] at B
  exact B.trans (by
    have A:0≤cap:=by unfold cap boundConst;positivity
    nlinarith [mul_nonneg A (sq_nonneg δ)])

theorem actual_edge_log_split {δ:ℝ}(hδ:0<δ)(h1:δ<1)
    (I:IntervalIntegrable rem volume (δ^2) 1):
    edgeFull δ=log δ/3-(1/2)*(∫ t in δ^2..1,rem t):=by
  have D:0<δ^2:=sq_pos_of_pos hδ
  have D1:δ^2≤1:=by nlinarith
  have S:IntervalIntegrable (fun t:ℝ=>t⁻¹) volume (δ^2) 1:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le D1]
    apply continuousOn_id.inv₀
    intro t ht;exact (D.trans_le ht.1).ne'
  have E: (fun t=>(nonzeroTrace t-1/t)/t) =
      (fun t=>(-(2/3:ℝ))*t⁻¹+rem t):=by
    funext t;unfold rem;ring
  have J:(∫ t in δ^2..1,t⁻¹)= -2*log δ:=by
    rw [integral_inv_of_pos D zero_lt_one,log_div one_ne_zero (pow_ne_zero 2 hδ.ne'),log_one,log_pow];ring
  unfold edgeFull edgeDet
  rw [E,intervalIntegral.integral_add (S.const_mul _) I,intervalIntegral.integral_const_mul,J]
  ring

/-- The bounded remainder has no logarithmic contribution. Local
integrability of the regulated heat remainder is a standard
spectral trace condition and is kept explicit here. -/
theorem universal_edge_log
    (I:∀δ:ℝ,0<δ→δ<1→IntervalIntegrable rem volume (δ^2) 1):
    Tendsto (fun δ=>edgeFull δ/(-log δ)) (𝓝[>] 0) (𝓝 (-1/3:ℝ)):=by
  have L:Tendsto (fun δ:ℝ=>-log δ) (𝓝[>] 0) atTop:=tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have U:Tendsto (fun δ:ℝ=>cap/(2*(-log δ))) (𝓝[>] 0) (𝓝 0):=by
    have J:=(L.const_div_atTop cap).div_const 2
    have E:(fun δ:ℝ=>cap/(2*(-log δ)))=(fun δ=>cap/(-log δ)/2):=by
      funext δ;rw [mul_comm,div_mul_eq_div_div]
    rw [E]
    simpa using J
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ U
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with δ h0 h1
  rw [actual_edge_log_split h0 h1 (I δ h0 h1)]
  have P:0< -log δ:=neg_pos.mpr (log_neg h0 h1)
  rw [Real.norm_eq_abs]
  have E:(log δ/3-(1/2)*∫ t in δ^2..1,rem t )/(-log δ)-((-1:ℝ)/3)=
      -(∫ t in δ^2..1,rem t)/(2*(-log δ)):=by
    have N:log δ≠0:=(log_neg h0 h1).ne
    field_simp [P.ne',N];ring
  rw [E,abs_div,abs_neg,abs_of_pos (mul_pos (by norm_num) P)]
  exact div_le_div_of_nonneg_right (integrated_rem_bound h0 h1) (by positivity)

theorem actual_universal_edge_log:
    Tendsto (fun δ=>edgeFull δ/(-log δ)) (𝓝[>] 0) (𝓝 (-1/3:ℝ)):=
  universal_edge_log (fun δ h0 h1=>actual_rem_integrable h0 h1)

theorem N4_log_coefficient:
    -(16/45:ℝ)-1/3= -(31/45:ℝ) ∧
    6*(-1/90:ℝ)+4*(-11/180:ℝ)+(-16/45-1/3)= -1:=by norm_num
#print axioms actual_rem_bound
#print axioms actual_edge_log_split
#print axioms actual_universal_edge_log
end AdS5CFT4.Gauge.EdgeHeat
