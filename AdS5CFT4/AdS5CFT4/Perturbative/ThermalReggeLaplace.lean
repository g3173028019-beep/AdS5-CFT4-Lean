import AdS5CFT4.Perturbative.ThermalReggeSaddle

/-! Matching real ballistic logarithmic upper and lower
bounds for the actual heat integral. Lower bound comes
from a concrete positive-length interval starting at
the true minimizer, not an assumed formal saddle
approximation. The regime change v=2μ is exact for this
real Regge-pole heat kernel: minRate is μ²+v²/4 on the
endpoint branch and μv on the interior Yukawa branch. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalRegge
open Real Filter MeasureTheory Set
open scoped Topology

theorem actual_ballistic_lower {m v:ℝ}(M:0 < m)(V:0≤v){ε:ℝ}(E:0 < ε):
    ∃C:ℝ,0 < C ∧ ∀T:ℝ,0 < T→
      C*Real.exp (-T*(minRate m v+ε))≤laplaceIntegral m v T:=by
  let u0:=optU m v
  let d:=ε/m^2
  have U:1≤u0:=optU_ge_one M
  have Up:0 < u0:=by linarith
  have D:0 < d:=by dsimp [d];positivity
  have C:0 < d*(u0+d)^(-3/2:ℝ):=by positivity
  refine ⟨d*(u0+d)^(-3/2:ℝ),C,?_⟩
  intro T P
  let k:ℝ:=(u0+d)^(-3/2:ℝ)*Real.exp (-T*(minRate m v+ε))
  have B(u:ℝ)(H:u∈Ioc u0 (u0+d)):k≤laplaceDensity m v T u:=by
    have Up':0 < u:=Up.trans H.1
    have X:m^2*u≤m^2*(u0+d):=mul_le_mul_of_nonneg_left H.2 (sq_nonneg m)
    have Y:v^2/(4*u)≤v^2/(4*u0):=
      div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by linarith [H.1])
    have Z:m^2*d=ε:=by dsimp [d];field_simp [M.ne']
    have L:exponent m v u≤minRate m v+ε:=by
      have S:exponent m v u0=minRate m v:=actual_rate_attain M V
      unfold exponent at S ⊢
      linarith
    unfold laplaceDensity k
    apply mul_le_mul
    · exact Real.rpow_le_rpow_of_nonpos Up' H.2 (by norm_num)
    · apply Real.exp_le_exp.mpr
      nlinarith
    · positivity
    · positivity
  have Hsub:Ioc u0 (u0+d)⊆Ioi (1:ℝ):=fun u H=>lt_of_le_of_lt U H.1
  have I:=laplace_integrable M V P
  have K:IntegrableOn (fun _:ℝ=>k) (Ioc u0 (u0+d)):=by
    exact integrableOn_const (by simp [Real.volume_Ioc])
  have L:(∫u in Ioc u0 (u0+d),k)≤∫u in Ioc u0 (u0+d),laplaceDensity m v T u:=by
    apply integral_mono_ae K (I.mono_set Hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u H
    exact B u H
  have R:(∫u in Ioc u0 (u0+d),laplaceDensity m v T u)≤laplaceIntegral m v T:=by
    unfold laplaceIntegral
    have N:0≤ᵐ[volume.restrict (Ioi (1:ℝ))] laplaceDensity m v T:=by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u U
      have P0:0 < u:=lt_trans zero_lt_one U
      unfold laplaceDensity
      positivity
    exact setIntegral_mono_set I N (Eventually.of_forall Hsub)
  have K':(∫u in Ioc u0 (u0+d),k)=d*k:=by
    rw [setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith),smul_eq_mul]
    ring
  rw [K'] at L
  unfold k at L
  rw [mul_assoc]
  exact L.trans R

theorem actual_ballistic_log_rate {m v:ℝ}(M:0 < m)(V:0≤v):
    Tendsto (fun T:ℝ=>Real.log (laplaceIntegral m v T)/T) atTop (𝓝 (-minRate m v)):=by
  apply tendsto_order.2
  constructor
  · intro a A
    let ε:=(-minRate m v-a)/2
    have E:0 < ε:=by dsimp [ε];linarith
    obtain ⟨C,Cp,L⟩:=actual_ballistic_lower M V E
    have Z:Tendsto (fun T:ℝ=>Real.log C/T) atTop (𝓝 0):=
      tendsto_const_nhds.div_atTop tendsto_id
    have H: a+minRate m v+ε<0:=by dsimp [ε];linarith
    filter_upwards [eventually_gt_atTop (0:ℝ),Z.eventually (lt_mem_nhds H)] with T P K
    have W:=Real.log_le_log (mul_pos Cp (exp_pos _)) (L T P)
    rw [log_mul Cp.ne' (exp_pos _).ne',log_exp] at W
    have Q:Real.log C/T-(minRate m v+ε)≤Real.log (laplaceIntegral m v T)/T:=by
      calc
        _=(Real.log C+(-T*(minRate m v+ε)))/T:=by field_simp [P.ne'] <;>ring
        _≤_:=div_le_div_of_nonneg_right W P.le
    linarith
  · intro a A
    obtain ⟨C,Cp,L⟩:=actual_ballistic_lower M V (by norm_num:0<(1:ℝ))
    have Z:Tendsto (fun T:ℝ=>Real.log 2/T) atTop (𝓝 0):=
      tendsto_const_nhds.div_atTop tendsto_id
    have H:0<a+minRate m v:=by linarith
    filter_upwards [eventually_gt_atTop (0:ℝ),Z.eventually (gt_mem_nhds H)] with T P K
    have Y:0 < laplaceIntegral m v T:=(mul_pos Cp (exp_pos _)).trans_le (L T P)
    have W:=Real.log_le_log Y (actual_ballistic_upper M V P)
    rw [log_mul (by norm_num: (2:ℝ)≠0) (exp_pos _).ne',log_exp] at W
    have Q:Real.log (laplaceIntegral m v T)/T≤Real.log 2/T-minRate m v:=by
      calc
        _≤(Real.log 2+(-T*minRate m v))/T:=div_le_div_of_nonneg_right W P.le
        _=_:=by field_simp [P.ne'] <;>ring
    linarith

theorem actual_ballistic_radial_rate {m v:ℝ}(M:0 < m)(V:0≤v):
    Tendsto (fun T:ℝ=>Real.log (radialHeat m T (v*T))/T) atTop (𝓝 (-minRate m v)):=by
  obtain ⟨C,Cp,L⟩:=actual_ballistic_lower M V (by norm_num:0<(1:ℝ))
  have A0:Tendsto (fun T:ℝ=>log T/T) atTop (𝓝 0):=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have B0:Tendsto (fun T:ℝ=>log Real.pi/T) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have E:= ((A0.add (((B0.sub A0).const_mul (3/2:ℝ)))).add (actual_ballistic_log_rate M V))
  simp only [zero_sub,neg_zero,mul_zero,zero_add] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T P
  have Q:0 < laplaceIntegral m v T:=(mul_pos Cp (exp_pos _)).trans_le (L T P)
  rw [actual_ballistic_heat_scale P,log_mul (by positivity) Q.ne',log_mul P.ne' (by positivity),
    log_rpow (by positivity),log_div Real.pi_ne_zero P.ne']
  field_simp [P.ne'] <;>ring

#print axioms actual_ballistic_lower
#print axioms actual_ballistic_log_rate
#print axioms actual_ballistic_radial_rate
end AdS5CFT4.Perturbative.ThermalRegge
