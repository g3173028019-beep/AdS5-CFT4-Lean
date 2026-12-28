import AdS5CFT4.Gauge.STUOpticalRegularQuadratic
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology BigOperators ComplexConjugate

theorem actual_analytic_regular_dc(P:STUOptical.Params){G:ℝ}(gp:0<G):
    ∃R:ℂ→End CVec,AnalyticAt ℂ R 0∧R 0=zeroReadCLM P.Q∧AnalyticAt ℂ (optAnalyticRegular R G) 0∧
      (∀ᶠ z in 𝓝 (0:ℂ),OpticalRead P.hp P.qp P.temp z (R z))∧
      (∀ᶠ z in 𝓝[{z:ℂ|0<z.re}] 0,R z=actualOpticalResponse P.hp P.qp P.temp z)∧
      ∀a:STUOptical.Vec,(optQuadratic a (optAnalyticRegular R G 0)).re=∑i:Fin 3,∑j:Fin 3,a i*STUIncoherent.regular P.Q G P.h i j*a j:=by
  obtain ⟨R,A,Z,F,E⟩:=actual_zero_optical_analytic P.hp P.qp P.temp
  let C:End CVec→L[ℂ]End CVec:=(-(((16*Real.pi*G:ℝ):ℂ)⁻¹)) • ContinuousLinearMap.id ℂ (End CVec)
  have U:AnalyticAt ℂ (optAnalyticRegular R G) 0:=by
    change AnalyticAt ℂ (C ∘ dslope R 0) 0
    exact (C.analyticAt (dslope R 0 0)).comp (A.dslope 0)
  refine ⟨R,A,Z,U,F,E,?_⟩
  intro a
  have W:Tendsto STUOptical.freq (𝓝[≠] (0:ℝ)) (𝓝 0):=by
    have C:Continuous STUOptical.freq:=continuous_const.mul continuous_ofReal
    simpa [STUOptical.freq] using C.continuousAt (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have L:Tendsto (fun ω=>(optQuadratic a (optAnalyticRegular R G (STUOptical.freq ω))).re) (𝓝[≠] (0:ℝ))
      (𝓝 ((optQuadratic a (optAnalyticRegular R G 0)).re)):=
    Complex.continuous_re.continuousAt.tendsto.comp ((optQuadratic a).continuous.continuousAt.tendsto.comp (U.continuousAt.tendsto.comp W))
  have T:Tendsto (fun ω=>(optQuadratic a (optAnalyticRegular R G (STUOptical.freq ω))).re) (𝓝[≠] (0:ℝ))
      (𝓝 (∑i:Fin 3,∑j:Fin 3,a i*STUIncoherent.regular P.Q G P.h i j*a j)):=by
    apply (STUOptical.actual_measured_dc_matrix P G a).congr'
    filter_upwards [(STUOptical.near_frequency P).filter_mono nhdsWithin_le_nhds,W.eventually F,self_mem_nhdsWithin] with ω H B w
    have wn:ω≠0:=w
    obtain ⟨c,V,D,S,J⟩:=B (STUOptical.complexSource a)
    have M:=actual_same_family_dc_value P gp wn H.1 H.2 a V D S
    rw [S,J] at M
    rw [opt_regular_quad_freq R Z gp wn a]
    simpa [opt_quadratic_apply,STUOptical.complexSource] using M.symm
  exact tendsto_nhds_unique L T
#print axioms actual_analytic_regular_dc
end AdS5CFT4.Gauge.STUOpticalAll
