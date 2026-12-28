import AdS5CFT4.Gauge.RVectorScreenRayleigh
/-! Physical screened eigenmode readout. The actual static Maxwell
equation and finite boundary fluxes, not an assumed equality of mass to
a trial Rayleigh quotient, yield the spectral lower bound. Existence of
lowest regular eigenmode/complete spectral measure is separate. -/
noncomputable section
namespace AdS5CFT4.Gauge.RVectorScreen
open Real Set Filter MeasureTheory
open scoped Topology Interval

def eqFlux(f d:ℝ→ℝ)(u:ℝ):ℝ:=p u*d u*f u
structure EigenMode (f d:ℝ→ℝ)(m2:ℝ) extends Regular f d:Prop where
  equation:∀u∈domain,HasDerivAt (fun u=>p u*d u) (-m2*w u*f u) u
  uv_deriv:∃c:ℝ,Tendsto (fun u=>d u/u) (𝓝[>] (0:ℝ)) (𝓝 c)
  horizon_deriv:∃c:ℝ,Tendsto d (𝓝[<] (1:ℝ)) (𝓝 c)

theorem eigenFlux_jet {f d:ℝ→ℝ}{m2:ℝ}(R:EigenMode f d m2)(u:ℝ)(h:u∈domain):
    HasDerivAt (eqFlux f d) (energy f d u-m2*normDensity f u) u:=by
  convert (R.equation u h).mul (R.actual_deriv u h) using 1
  · rfl
  · unfold energy normDensity;ring

theorem eigenFlux_lower {f d:ℝ→ℝ}{m2:ℝ}(R:EigenMode f d m2):
    Tendsto (eqFlux f d) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  obtain ⟨c,C⟩:=R.uv;obtain ⟨b,B⟩:=R.uv_deriv
  have E:=((AxionScreen.ε_limit.pow 4).const_sub 1).mul B |>.mul C |>.mul (AxionScreen.ε_limit.pow 2)
  have A:Tendsto (fun u=>(1-u^4)*(d u/u)*(f u/u^2)*u^2) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using E
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with u (h:0<u)
  unfold eqFlux p;field_simp [h.ne'] <;>ring

theorem eigenFlux_upper {f d:ℝ→ℝ}{m2:ℝ}(R:EigenMode f d m2):
    Tendsto (eqFlux f d) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  obtain ⟨c,C⟩:=R.horizon;obtain ⟨b,B⟩:=R.horizon_deriv
  have U:Tendsto (fun u:ℝ=>u) (𝓝[<] 1) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have E:=((U.pow 4).const_sub 1).div U (by norm_num) |>.mul B |>.mul C
  unfold eqFlux p
  simpa using E

theorem actual_eigen_rayleigh {f d:ℝ→ℝ}{m2:ℝ}(R:EigenMode f d m2):m2=rayleigh f d:=by
  have E:=AxionScreen.cutoff_limit R.finite_energy
  have N:=AxionScreen.cutoff_limit R.finite_norm
  have A:=eigenFlux_lower R
  have B:=(eigenFlux_upper R).comp AxionScreen.left_of_one
  have O:=E.sub (N.const_mul m2)
  have F:=B.sub A
  have H:Tendsto (fun t=>(∫u in t..1-t,energy f d u)-m2*(∫u in t..1-t,normDensity f u))
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply (show Tendsto (fun t=>eqFlux f d (1-t)-eqFlux f d t) (𝓝[>] (0:ℝ)) (𝓝 0) by simpa [Function.comp_def] using F).congr'
    filter_upwards [AxionScreen.small_cutoff] with t ht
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

theorem actual_mass_gap {f d:ℝ→ℝ}{m:ℝ}(R:EigenMode f d (m^2))(hm:0≤m):2≤m:=by
  have A:=rayleigh_lower R.toRegular
  rw [←actual_eigen_rayleigh R] at A
  by_contra! H
  have P:m^2<2^2:=pow_lt_pow_left₀ H hm (by decide :2≠0)
  linarith

theorem physical_mass_gap {f d:ℝ→ℝ}{L H m:ℝ}(hl:0<L)(hh:0<H)
    (R:EigenMode f d (m^2))(hm:0≤m):
    2*Real.pi*(H/(Real.pi*L^2))≤m*H/L^2:=by
  have A:=mul_le_mul_of_nonneg_right (actual_mass_gap R hm) (div_pos hh (sq_pos_of_pos hl)).le
  have E:2*Real.pi*(H/(Real.pi*L^2))=2*(H/L^2):=by
    field_simp [hl.ne',Real.pi_ne_zero]
  rw [E]
  convert A using 1 <;>ring

theorem lowest_spectral_bracket {m:ℝ}(hm:0≤m)(R:m^2=infimum):
    2≤m ∧ m≤sqrt (848/165):=by
  obtain ⟨A,B⟩:=exact_bounds
  rw [←R] at A B
  constructor
  · by_contra! H
    have P:m^2<2^2:=pow_lt_pow_left₀ H hm (by decide :2≠0)
    linarith
  · rw [←sqrt_sq hm]
    exact sqrt_le_sqrt B
#print axioms actual_eigen_rayleigh
#print axioms physical_mass_gap
#print axioms lowest_spectral_bracket
end AdS5CFT4.Gauge.RVectorScreen
