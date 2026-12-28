import AdS5CFT4.Gauge.ShearPhysicalBoundaryContinuity
/-! The positive-frequency absorptive physical boundary value is the
boundary value of the actual holomorphic canonical response, not
just an unrelated real-frequency solution. Any local UV terms
at q=−iω are real and therefore do not alter the spectral density. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter RealFrequency
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
theorem boundary_counter_real (ω s:ℝ): (counterC (-I*(ω:ℂ)) s).im=0:=by
  unfold counterC;rw [boundary_alpha,boundary_beta]
  simp [←Complex.ofReal_mul,←Complex.ofReal_div,←Complex.ofReal_pow,←Complex.ofReal_add]
theorem real_uv_finite {ω:ℝ} {h:0<ω} (M:Scattering ω h):
    Tendsto (fun u=>(boundaryPair M u).2/M.a-counterC (-I*(ω:ℂ)) (us (narrow ω h) u))
      (𝓝[>] (0:ℝ)) (𝓝 (betaC (-I*(ω:ℂ))+4*M.b/M.a)):=by
  let B:=narrow ω h
  let q:ℂ:=-I*(ω:ℂ)
  have S:Law 4 (uvDataC q B 1 0) M.S:=by rw [boundary_uvData];exact M.lawS
  have N:Law 4 (uvDataC q B 0 1) M.N:=by rw [boundary_uvData];exact M.lawN
  have A:=(uvCanon_finite S).const_mul M.a
  have D:=(uvCanon_finite N).const_mul M.b
  simp only [one_mul,zero_mul,mul_zero,add_zero,zero_add,sub_zero,mul_one] at A D
  have C:=A.add D
  rw [mul_comm M.b 4] at C
  have E:Tendsto (fun u=>(boundaryPair M u).2-M.a*counterC q (us B u)) (𝓝[>] (0:ℝ)) (𝓝 (M.a*betaC q+4*M.b)):=by
    apply C.congr'
    filter_upwards with u
    have P:uvPairC q B 1 M.S u=uvPair ω B 1 M.S u:=boundary_uvPair ω B 1 M.S u
    have Q:uvPairC q B 0 M.N u=uvPair ω B 0 M.N u:=boundary_uvPair ω B 0 M.N u
    have P':uCanonC q B 1 M.S u=uCanon ω B 1 M.S u:=congrArg Prod.snd P
    have Q':uCanonC q B 0 M.N u=uCanon ω B 0 M.N u:=congrArg Prod.snd Q
    rw [P',Q']
    unfold boundaryPair uvPair
    simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul];ring
  have T:=E.const_mul M.a⁻¹
  have n:=scattering_source_ne M
  have e:M.a⁻¹*(M.a*betaC q+4*M.b)=betaC q+4*M.b/M.a:=by field_simp [n] <;>ring
  rw [e] at T
  apply T.congr'
  filter_upwards with u
  dsimp only [B,q]
  field_simp [n] <;>ring
theorem real_response_im {ω:ℝ} {h:0<ω} (M:Scattering ω h):
    (betaC (-I*(ω:ℂ))+4*M.b/M.a).im=ω/‖M.a‖^2:=by
  have C:=real_uv_finite M
  have E:=Complex.continuous_im.continuousAt.tendsto.comp C
  have L:Tendsto (fun u=>((boundaryPair M u).2/M.a).im) (𝓝[>] (0:ℝ))
      (𝓝 ((betaC (-I*(ω:ℂ))+4*M.b/M.a).im)):=by
    apply E.congr'
    filter_upwards with u
    change ((boundaryPair M u).2/M.a-counterC (-I*(ω:ℂ)) (us (narrow ω h) u)).im=((boundaryPair M u).2/M.a).im
    rw [Complex.sub_im,boundary_counter_real,sub_zero]
  exact tendsto_nhds_unique L (source_normalized_absorption M).1
theorem retarded_boundary_absorption {ω:ℝ} (h:0<ω):
    ∃M:Scattering ω h,
      Tendsto (fun q=>(actualResponse q).im) (𝓝[{q:ℂ|0<q.re}] (-I*(ω:ℂ))) (𝓝 (ω/‖M.a‖^2)) ∧ 0<ω/‖M.a‖^2:=by
  obtain ⟨M,A⟩:=actual_response_boundary h
  have E:=Complex.continuous_im.continuousAt.tendsto.comp A
  rw [real_response_im M] at E
  exact ⟨M,E,(source_normalized_absorption M).2⟩
#print axioms retarded_boundary_absorption
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

