import AdS5CFT4.Gauge.STUOpticalMatrixFlux
/-! Independent static transfer now follows from an actual analytic
ingoing EF BVP; the measured regular Kubo quadratic tends to the
true earlier horizon conductance matrix for every real source.
No statement about the separate Drude delta or general finite k. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUOptical
open Real Complex Filter Set Matrix
open ShearVolterra (Seg)
open scoped Topology BigOperators ComplexConjugate
def complexSource(a:Vec):CV:=fun i=>(a i:ℂ)
def dcRead(P:Params)(G:ℝ)(a:Vec)(ω:ℝ):ℝ:=
  ∑i:I,STUIncoherent.sigmaH P.Q G P.h i*
    ((profile P (freq ω) (complexSource a) i VectorShear.one).re^2+
      (profile P (freq ω) (complexSource a) i VectorShear.one).im^2)
theorem actual_dc_limit(P:Params)(G:ℝ)(a:Vec):
    Tendsto (dcRead P G a) (𝓝 0) (𝓝 (STUIncoherent.absorption P.Q G P.h a)):=by
  have F:Tendsto freq (𝓝 0) (𝓝 0):=by
    have C:Continuous freq:=continuous_const.mul continuous_ofReal
    simpa [freq] using (C.continuousAt (x:=0)).tendsto
  have H(i:I):Tendsto (fun ω=>profile P (freq ω) (complexSource a) i VectorShear.one) (𝓝 0)
      (𝓝 (STUIncoherent.modeA P.Q a P.h i:ℂ)):=by
    have J:((cmat (S P 1))*ᵥcomplexSource a) i=(STUIncoherent.modeA P.Q a P.h i:ℂ):=by
      rw [←show (S P 1*ᵥa) i=STUIncoherent.modeA P.Q a P.h i by
        simpa using static_binding P (u:=1) zero_lt_one a i]
      simp [cmat,complexSource,Matrix.mulVec,dotProduct]
    rw [←J]
    exact (horizon_convergence P (complexSource a) i).comp F
  have T(i:I):Tendsto (fun ω=>STUIncoherent.sigmaH P.Q G P.h i*
      ((profile P (freq ω) (complexSource a) i VectorShear.one).re^2+
        (profile P (freq ω) (complexSource a) i VectorShear.one).im^2)) (𝓝 0)
      (𝓝 (STUIncoherent.sigmaH P.Q G P.h i*(STUIncoherent.modeA P.Q a P.h i)^2)):=by
    simpa [Function.comp_def] using
      ((((continuous_re.continuousAt.tendsto.comp (H i)).pow 2).add
        ((continuous_im.continuousAt.tendsto.comp (H i)).pow 2)).const_mul
        (STUIncoherent.sigmaH P.Q G P.h i))
  unfold dcRead
  simpa only [STUIncoherent.absorption,Fin.sum_univ_three] using ((T 0).add (T 1)).add (T 2)
theorem near_frequency(P:Params):∀ᶠ ω:ℝ in 𝓝 0,
    Volterra.good (input P) (freq ω)∧IsUnit (Volterra.source (input P) (freq ω)):=by
  have F:Tendsto freq (𝓝 0) (𝓝 0):=by
    have C:Continuous freq:=continuous_const.mul continuous_ofReal
    simpa [freq] using (C.continuousAt (x:=0)).tendsto
  exact F.eventually (near_physical_family P)
theorem physical_flux_value(P:Params){G:ℝ}(gp:0<G)(a:Vec){ω:ℝ}(wn:ω≠0)
    (hs:Volterra.good (input P) (freq ω))(H:IsUnit (Volterra.source (input P) (freq ω))):
    let m:=actualMode P hs (complexSource a)
    Tendsto (fun u=> -power (P:=P) m u/(16*Real.pi*G*ω)) (𝓝[>] (0:ℝ))
      (𝓝 (dcRead P G a ω)):=by
  dsimp only
  let m:=actualMode P hs (complexSource a)
  have F:∀u∈Set.Ioo (0:ℝ) 1,power (P:=P) m u=hPower (P:=P) m:=by
    intro u hu
    have R:=power_horizon (P:=P) m (fun i=>(rawA_cont P (freq ω) _ i).continuousAt)
      (fun i=>(rawD_cont P (freq ω) _ i).continuousAt)
    have E:Tendsto (power (P:=P) m) (𝓝[<] (1:ℝ)) (𝓝 (power (P:=P) m u)):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with v hv vp
      exact power_constant (P:=P) m hu ⟨vp,hv⟩
    exact tendsto_nhds_unique E R
  have A:Tendsto (fun u=> -power (P:=P) m u/(16*Real.pi*G*ω)) (𝓝[>] (0:ℝ))
      (𝓝 (-hPower (P:=P) m/(16*Real.pi*G*ω))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with u hu hv
    rw [F u ⟨hu,hv⟩]
  have D: -hPower (P:=P) m/(16*Real.pi*G*ω)=dcRead P G a ω:=by
    unfold hPower dcRead
    simp only [show ∀i,m.a 1 i=profile P (freq ω) (complexSource a) i VectorShear.one from
      fun i=>(value_profile P (freq ω) (complexSource a) VectorShear.one i).symm]
    have α(i:I):STURCurrentMode.α P.Q P.h 1 i/(16*Real.pi*G)=STUIncoherent.sigmaH P.Q G P.h i:=by
      have E:=STURCurrentMode.actual_alpha P.hp (y:=1) zero_lt_one P.qp i
      rw [div_one] at E
      rw [←E,STUIncoherent.actual_alpha_normalization gp P.hp P.qp]
    simp_rw [←α]
    norm_num [Fin.sum_univ_three]
    field_simp [wn,gp.ne',Real.pi_ne_zero] <;>ring
  rw [D] at A
  exact A
#print axioms actual_dc_limit
#print axioms physical_flux_value
end AdS5CFT4.Gauge.STUOptical
