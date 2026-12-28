import AdS5CFT4.Moduli.RadialAnnulusZeroMode
import AdS5CFT4.Moduli.RadialAnnulusRiccati
/-! Actual left-Dirichlet, right-variable endpoint HJ response
and continuous BF crossover. All statements at finite positive
interval length in the checked subtraction scheme. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Real Filter Set
open scoped Topology

theorem hyper_left_dirichlet {nu a s:ℝ}(np:0<nu)(hs:a<s)(B:ℝ)(hn:B≠0):
    logMomentum (hyperSolution nu a s 0 B) s=admittance nu (s-a):=by
  unfold logMomentum
  change hd nu a s 0 B s/hv nu a s 0 B s=_
  rw [(hyper_endpoints np hs 0 B).2,(exact_hyper_flux nu a s 0 B).2]
  simp [hn]

theorem admittance_jet {nu l:ℝ}(np:0<nu)(lp:0<l):
    HasDerivAt (admittance nu) (nu^2-(admittance nu l)^2) l:=by
  have sp:=sinh_pos_iff.mpr (mul_pos np lp)
  have H:=((hasDerivAt_id' l).const_mul nu)
  have J:=((H.cosh.const_mul nu).fun_div H.sinh sp.ne')
  convert J using 1
  · rfl
  · simp [admittance]
    field_simp [sp.ne'] <;>ring

theorem actual_HJ_zero_mode {nu l:ℝ}(np:0<nu)(lp:0<l)(B:ℝ):
    HasDerivAt (fun t=>admittance nu t*B^2) ((nu^2-(admittance nu l)^2)*B^2) l:=
  (admittance_jet np lp).mul_const _

theorem admittance_BF_limit {l:ℝ}(lp:0<l):
    Tendsto (fun nu=>admittance nu l) (𝓝[≠] 0) (𝓝 (1/l)) ∧
      Tendsto (fun nu=>transfer nu l) (𝓝[≠] 0) (𝓝 (1/l)):=by
  have H:=((hasDerivAt_id' (0:ℝ)).mul_const l).sinh
  have J:HasDerivAt (fun nu:ℝ=>sinh (nu*l)) l 0:=by simpa using H
  have P:Tendsto (fun nu:ℝ=>sinh (nu*l)/nu) (𝓝[≠] 0) (𝓝 l):=by
    simpa [slope,div_eq_mul_inv,mul_comm] using J.tendsto_slope_zero
  have Q:Tendsto (fun nu:ℝ=>nu/sinh (nu*l)) (𝓝[≠] 0) (𝓝 (1/l)):=by
    simpa [one_div,inv_div] using P.inv₀ lp.ne'
  refine ⟨?_,Q⟩
  have C:Continuous (fun nu:ℝ=>cosh (nu*l)):=by fun_prop
  have C0:Tendsto (fun nu:ℝ=>cosh (nu*l)) (𝓝[≠] 0) (𝓝 1):=by
    simpa using (C.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have X:=Q.mul C0
  apply (show Tendsto (fun nu:ℝ=>(nu/sinh (nu*l))*cosh (nu*l)) (𝓝[≠] 0) (𝓝 (1/l)) by simpa using X).congr'
  filter_upwards with nu
  unfold admittance
  ring

#print axioms hyper_left_dirichlet
#print axioms admittance_jet
#print axioms actual_HJ_zero_mode
#print axioms admittance_BF_limit
end AdS5CFT4.Moduli.RadialAnnulus
