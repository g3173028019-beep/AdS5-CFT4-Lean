import AdS5CFT4.Gauge.RNScalarLogTrial
/-! Uniform actual near-horizon limit of the compact log trial.
No exchange of near-extremal or unbounded integration limits:
the physical finite interval is rescaled to the fixed compact
unit interval. Positive continuous throat coefficients give
genuine continuity of the transformed integral at ε=0. A strict
BF violation then gives negative exterior quadratic form for
arbitrarily small positive radial supports. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Real MeasureTheory Set Filter
open scoped Topology Interval
def extendedDensity (L H a q M2 T ε s:ℝ):ℝ:=transformedDensity L H a q M2 |ε| T s
theorem extended_continuous {L H:ℝ} (lp:0<L) (hp:0<H) (a q M2:ℝ) {T:ℝ} (Tp:0<T):
    Continuous (Function.uncurry (extendedDensity L H a q M2 T)):=by
  let U:=fun (p : ℝ × ℝ) =>zoom H |p.1| T p.2
  have C:Continuous U:=by unfold U zoom;fun_prop
  have P(p:ℝ×ℝ):0<U p:=by unfold U zoom;positivity
  have B:Continuous (fun (p : ℝ × ℝ) =>throatB L H (U p)):=by
    apply continuousOn_univ.mp
    exact (throatB_continuous lp).comp C.continuousOn (fun p _=>P p)
  have V:Continuous (fun (p : ℝ × ℝ) =>reducedPotential L H a q M2 (U p)):=by
    apply continuousOn_univ.mp
    exact (reduced_continuous lp hp).comp C.continuousOn (fun p _=>P p)
  have A:Continuous (fun (p : ℝ × ℝ) =>bumpD p.2/T-bump p.2/2):=
    ((bumpD_cont.comp continuous_snd).div_const T).sub ((bump_cont.comp continuous_snd).div_const 2)
  have D:Continuous (fun (p : ℝ × ℝ) =>U p^3/L^3):=(C.pow 3).div_const _
  unfold extendedDensity transformedDensity Function.uncurry
  exact (D.const_mul T).mul ((B.mul (A.pow 2)).add (V.mul ((bump_cont.comp continuous_snd).pow 2)))
theorem actual_zero_density {L H:ℝ} (lp:0<L) (hp:0<H) (a q M2:ℝ) {T:ℝ} (Tp:0<T) (s:ℝ):
    extendedDensity L H a q M2 T 0 s=(H^3/L^3*throatB L H H)*logEnergyDensity (betaIR L H a q M2) T s:=by
  unfold extendedDensity transformedDensity zoom logEnergyDensity betaIR
  norm_num
  field_simp [(B_positive lp hp hp).ne',lp.ne',Tp.ne'] <;>ring
def exteriorTrialEnergy (L H a q M2 ε T:ℝ):ℝ:=
  ∫u in zoom H ε T 0..zoom H ε T 1,
    radialDensity L H a q M2 u (trialCore H ε T u) (trialCoreD H ε T u)
theorem actual_near_limit {L H a T:ℝ} (lp:0<L) (hp:0<H) (Tp:0<T)
    (ext:a^2*L^2=6*H^6) (q M2:ℝ):
    Tendsto (fun ε=>exteriorTrialEnergy L H a q M2 ε T) (𝓝[>] (0:ℝ))
      (𝓝 ((H^3/L^3*throatB L H H)*((2/105)/T+betaIR L H a q M2*T/630))) :=by
  have C:=continuous_parametric_integral_of_continuous (μ:=volume) (extended_continuous lp hp a q M2 Tp)
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  have I:Continuous (fun ε:ℝ=>∫s in (0:ℝ)..1,extendedDensity L H a q M2 T ε s):=by
    have E:(fun ε:ℝ=>∫s in (0:ℝ)..1,extendedDensity L H a q M2 T ε s)=
        fun ε:ℝ=>∫s:ℝ in Icc 0 1,extendedDensity L H a q M2 T ε s:=by
      funext ε
      rw [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
    rw [E]
    exact C
  have J: (∫s in (0:ℝ)..1,extendedDensity L H a q M2 T 0 s)=
      (H^3/L^3*throatB L H H)*((2/105)/T+betaIR L H a q M2*T/630):=by
    simp_rw [actual_zero_density lp hp a q M2 Tp]
    rw [intervalIntegral.integral_const_mul,actual_log_energy Tp]
  have H:Tendsto (fun ε:ℝ=>∫s in (0:ℝ)..1,extendedDensity L H a q M2 T ε s)
      (𝓝[>] (0:ℝ)) (𝓝 ((H^3/L^3*throatB L H H)*((2/105)/T+betaIR L H a q M2*T/630))):=by
    rw [←J]
    exact I.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with ε ep
  have ep0:0<ε:=ep
  unfold exteriorTrialEnergy extendedDensity
  simp_rw [abs_of_pos ep0]
  exact (true_core_action lp hp ep0 Tp ext q M2).symm
theorem negative_near_horizon {L H a T:ℝ} (lp:0<L) (hp:0<H) (Tp:0<T)
    (ext:a^2*L^2=6*H^6) (q M2:ℝ) (viol:betaIR L H a q M2*T^2< -12):
    ∀ᶠ ε in 𝓝[>] (0:ℝ),exteriorTrialEnergy L H a q M2 ε T<0:=by
  have A:0<H^3/L^3*throatB L H H:=by positivity [B_positive lp hp hp]
  have B:((2/105)/T+betaIR L H a q M2*T/630)<0:=by
    rw [←actual_log_energy Tp]
    exact BF_violating_negative Tp viol
  exact (actual_near_limit lp hp Tp ext q M2).eventually (Iio_mem_nhds (mul_neg_of_pos_of_neg A B))
theorem arbitrarily_local_negative {L H a T δ:ℝ} (lp:0<L) (hp:0<H) (Tp:0<T) (δp:0<δ)
    (ext:a^2*L^2=6*H^6) (q M2:ℝ) (viol:betaIR L H a q M2*T^2< -12):
    ∃ε:ℝ,0<ε ∧ H<zoom H ε T 0 ∧ zoom H ε T 1<H+δ ∧ exteriorTrialEnergy L H a q M2 ε T<0:=by
  have V:∀ᶠ ε in 𝓝[>] (0:ℝ),ε<δ/exp T:=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos δp (exp_pos _)))
  have E:∀ᶠ ε in 𝓝[>] (0:ℝ),0<ε ∧ ε<δ/exp T ∧ exteriorTrialEnergy L H a q M2 ε T<0:=by
    filter_upwards [self_mem_nhdsWithin,V,negative_near_horizon lp hp Tp ext q M2 viol] with ε ep lt neg
    exact ⟨ep,lt,neg⟩
  obtain ⟨ε,ep,lt,neg⟩:=E.exists
  refine ⟨ε,ep,zoom_exterior ep T 0,?_,neg⟩
  have e:ε*exp T<δ:=(lt_div_iff₀ (exp_pos _)).mp lt
  simpa [zoom] using add_lt_add_left e H
#print axioms actual_near_limit
#print axioms arbitrarily_local_negative
end AdS5CFT4.Gauge.RNScalar

