import AdS5CFT4.Gauge.AxionScreenRayleigh
import AdS5CFT4.Gauge.AxionScreenEquation
/-! Actual eigenfunction energy readout for the original static strong
axion. The local flux equation and the independently derived gap estimate
combine without postulating an eigenvalue. Existence of a minimizer and
identifying it as the lightest all-CT-odd IIB state are external spectral
and holographic inputs, not inferred from the trial energy statement. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionScreen
open Real Set Filter MeasureTheory
open scoped Topology Interval

def eqFlux(f d:ℝ→ℝ)(u:ℝ):ℝ:=p u*d u*f u
structure EigenMode (f d:ℝ→ℝ)(m2:ℝ) extends Regular f d:Prop where
  equation:∀u∈domain,HasDerivAt (fun u=>p u*d u) (-m2*w u*f u) u
  uv_deriv:∃c:ℝ,Tendsto (fun u=>d u/u^3) (𝓝[>] (0:ℝ)) (𝓝 c)
  horizon_deriv:∃c:ℝ,Tendsto d (𝓝[<] (1:ℝ)) (𝓝 c)

theorem eigenFlux_jet {f d:ℝ→ℝ}{m2:ℝ}(R:EigenMode f d m2)(u:ℝ)(h:u∈domain):
    HasDerivAt (eqFlux f d) (energy f d u-m2*normDensity f u) u:=by
  convert (R.equation u h).mul (R.actual_deriv u h) using 1
  · rfl
  · unfold energy normDensity;ring

theorem eigenFlux_lower {f d:ℝ→ℝ}{m2:ℝ}(R:EigenMode f d m2):
    Tendsto (eqFlux f d) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  obtain ⟨c,C⟩:=R.uv
  obtain ⟨b,B⟩:=R.uv_deriv
  have E:=((ε_limit.pow 4).const_sub 1).mul B |>.mul C |>.mul (ε_limit.pow 4)
  have A:Tendsto (fun u=>(1-u^4)*(d u/u^3)*(f u/u^4)*u^4) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using E
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with u (h:0<u)
  unfold eqFlux p;field_simp [h.ne'] <;>ring

theorem eigenFlux_upper {f d:ℝ→ℝ}{m2:ℝ}(R:EigenMode f d m2):
    Tendsto (eqFlux f d) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  obtain ⟨c,C⟩:=R.horizon
  obtain ⟨b,B⟩:=R.horizon_deriv
  have U:Tendsto (fun u:ℝ=>u) (𝓝[<] 1) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have E:=((U.pow 4).const_sub 1).div (U.pow 3) (by norm_num) |>.mul B |>.mul C
  change Tendsto (fun u=>(1-u^4)/u^3*d u*f u) _ _
  exact (by simpa using E)

theorem actual_eigen_rayleigh {f d:ℝ→ℝ}{m2:ℝ}(R:EigenMode f d m2):m2=rayleigh f d:=by
  have E:=cutoff_limit R.finite_energy
  have N:=cutoff_limit R.finite_norm
  have A:=eigenFlux_lower R
  have B:=(eigenFlux_upper R).comp left_of_one
  have O:=E.sub (N.const_mul m2)
  have F:=B.sub A
  have H:Tendsto (fun t=>(∫u in t..1-t,energy f d u)-m2*(∫u in t..1-t,normDensity f u))
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply (show Tendsto (fun t=>eqFlux f d (1-t)-eqFlux f d t) (𝓝[>] (0:ℝ)) (𝓝 0) by simpa [Function.comp_def] using F).congr'
    filter_upwards [small_cutoff] with t ht
    have ab:t≤1-t:=by linarith [ht.2]
    have S:Icc t (1-t)⊆domain:=fun u hu=>⟨ht.1.trans_le hu.1,hu.2.trans_lt (by linarith [ht.1])⟩
    have eI:=((energy_cont R.toRegular).mono S).intervalIntegrable_of_Icc ab (μ:=volume)
    have nI:=((norm_cont R.toRegular).mono S).intervalIntegrable_of_Icc ab (μ:=volume)
    have D:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=t) (b:=1-t)
      (fun u hu=>eigenFlux_jet R u (S (by simpa [uIcc_of_le ab] using hu))) (eI.sub (nI.const_mul m2))
    rw [intervalIntegral.integral_sub eI (nI.const_mul m2),intervalIntegral.integral_const_mul] at D
    exact D.symm
  have K:=tendsto_nhds_unique O H
  unfold rayleigh
  apply (eq_div_iff R.positive_norm.ne').mpr
  linarith

theorem actual_eigen_lower {f d:ℝ→ℝ}{m2:ℝ}(R:EigenMode f d m2):23/2≤m2:=by
  rw [actual_eigen_rayleigh R];exact rayleigh_lower R.toRegular
/-- A genuine lowest spectral realization, if provided independently, is
constrained by the two true quadratic-form bounds. -/
theorem lowest_spectral_bracket {m:ℝ}(h:0≤m)(Realizes:m^2=infimum):
    sqrt (23/2)≤m ∧ m<sqrt (1159/100):=by
  obtain ⟨A,B⟩:=exact_bounds
  rw [←Realizes] at A B
  constructor
  · rw [←sqrt_sq h];exact sqrt_le_sqrt A
  · rw [←sqrt_sq h];apply sqrt_lt_sqrt (sq_nonneg m)
    exact B.trans_lt (by norm_num)
#print axioms actual_eigen_rayleigh
#print axioms actual_eigen_lower
#print axioms lowest_spectral_bracket
end AdS5CFT4.Gauge.AxionScreen
