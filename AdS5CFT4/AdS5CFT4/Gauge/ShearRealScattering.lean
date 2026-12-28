import AdS5CFT4.Gauge.ShearRealUVTransfer
import AdS5CFT4.Gauge.ShearRealJostTransform
/-! # Actual positive-real-frequency Dirichlet source is never zero
The horizon Jost state at s=a is matched, by the independent,
nondegenerate original canonical Wronskian, to the two real UV
data solutions. Source-freeness would imply zero UV flux, contradicting
the independently evaluated horizon flux ω. The positive absorptive
limit is directly canonical; only real local contacts are immaterial. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open Complex Real Set Filter
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology ComplexConjugate
def horPair (ω:ℝ) (h:0<ω) (t:ℝ):UP:=(tensor ω h t,canonical ω h t)
structure Scattering (ω:ℝ) (h:0<ω) where
  S:X
  N:X
  lawS:Law 4 (uvData ω (narrow ω h) 1 0) S
  lawN:Law 4 (uvData ω (narrow ω h) 0 1) N
  a:ℂ
  b:ℂ
  matching:a•uvPair ω (narrow ω h) 1 S 1+b•uvPair ω (narrow ω h) 0 N 1=horPair ω h 0
theorem scattering_exists (ω:ℝ) (h:0<ω):Nonempty (Scattering ω h):=by
  let B:=narrow ω h
  obtain ⟨S,A⟩:=uv_law_exists ω B 1 0
  obtain ⟨N,D⟩:=uv_law_exists ω B 0 1
  have e:=uv_basis_det A D
  let W:=horPair ω h 0
  let a:=uvDet W (uvPair ω B 0 N 1)/4
  let b:=uvDet (uvPair ω B 1 S 1) W/4
  exact ⟨⟨S,N,A,D,a,b,(cramer_uv _ _ _ e).symm⟩⟩
def scattering (ω:ℝ) (h:0<ω):Scattering ω h:=Classical.choice (scattering_exists ω h)
def boundaryPair {ω:ℝ} {h:0<ω} (M:Scattering ω h) (u:ℝ):UP:=
  M.a•uvPair ω (narrow ω h) 1 M.S u+M.b•uvPair ω (narrow ω h) 0 M.N u
theorem boundary_solves {ω:ℝ} {h:0<ω} (M:Scattering ω h):
    uvSolves ω (narrow ω h) (boundaryPair M):=uvLinear M.a M.b (uvPair_d M.lawS) (uvPair_d M.lawN)
theorem boundary_cont {ω:ℝ} {h:0<ω} (M:Scattering ω h) {u:ℝ} (p:0<u):
    ContinuousAt (boundaryPair M) u:=
  ((uvPair_contAt ω (narrow ω h) 1 M.S p).const_smul M.a).add ((uvPair_contAt ω (narrow ω h) 0 M.N p).const_smul M.b)
theorem boundary_flux {ω:ℝ} {h:0<ω} (M:Scattering ω h) {u:ℝ} (p:u∈Ioc (0:ℝ) 1):
    pairFlux (boundaryPair M u)=ω:=by
  rw [pairFlux_const (boundary_solves M) (fun _ p=>boundary_cont M p) p]
  change pairFlux (M.a•uvPair ω (narrow ω h) 1 M.S 1+M.b•uvPair ω (narrow ω h) 0 M.N 1)=ω
  rw [M.matching]
  exact canonical_flux h (by norm_num)
theorem boundary_source {ω:ℝ} {h:0<ω} (M:Scattering ω h):
    Tendsto (fun u=>(boundaryPair M u).1) (𝓝[>] (0:ℝ)) (𝓝 M.a):=by
  have C:=((uTensor_limit ω (narrow ω h) 1 M.S).const_mul M.a).add ((uTensor_limit ω (narrow ω h) 0 M.N).const_mul M.b)
  simp only [mul_one,mul_zero,add_zero] at C
  exact C
theorem scattering_source_ne {ω:ℝ} {h:0<ω} (M:Scattering ω h):M.a≠0:=by
  intro z
  have C: Tendsto (fun u=>(boundaryPair M u).2) (𝓝[>] (0:ℝ)) (𝓝 (M.b*4)):=by
    have N:=normalCanon_limit M.lawN
    have E:=N.const_mul M.b;simp only [mul_one] at E
    convert E using 1
    funext u;unfold boundaryPair;rw [z,zero_smul,zero_add];rfl
  have S:=boundary_source M;rw [z] at S
  have D:= (continuous_conj.continuousAt.tendsto.comp S).mul C
  simp only [map_zero,zero_mul] at D
  have F:=continuous_im.continuousAt.tendsto.comp D
  have J:Tendsto (fun u=>pairFlux (boundaryPair M u)) (𝓝[>] (0:ℝ)) (𝓝 0):=by unfold pairFlux;exact F
  have G:∀ᶠ u:ℝ in 𝓝[>] 0,pairFlux (boundaryPair M u)=ω:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with u hu p
    exact boundary_flux M ⟨hu,p.le⟩
  have eq:=tendsto_nhds_unique tendsto_const_nhds (J.congr' G)
  exact h.ne' eq
theorem boundary_source2 {ω:ℝ} {h:0<ω} (M:Scattering ω h):
    Tendsto (fun u=>((boundaryPair M u).1-M.a)/(us (narrow ω h) u:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (M.a*(alpha ω:ℂ))):=by
  have C:=((uTensor2_limit M.lawS).const_mul M.a).add ((uTensor2_limit M.lawN).const_mul M.b)
  simp only [one_mul,zero_mul,mul_zero,add_zero] at C
  apply C.congr'
  filter_upwards with u
  unfold boundaryPair uvPair;simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,sub_zero]
  ring
theorem boundary_canon2 {ω:ℝ} {h:0<ω} (M:Scattering ω h):
    Tendsto (fun u=>(us (narrow ω h) u:ℂ)^2*(boundaryPair M u).2) (𝓝[>] (0:ℝ)) (𝓝 (M.a*2*(alpha ω:ℂ))):=by
  have C:=((uCanon2_limit M.lawS).const_mul M.a).add ((uCanon2_limit M.lawN).const_mul M.b)
  simp only [mul_one,mul_zero,add_zero] at C
  convert C using 1
  · funext u;unfold boundaryPair uvPair;simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul];ring
  · ring
theorem finite_im_current {ω:ℝ} {h:0<ω} (M:Scattering ω h):
    Tendsto (fun u=>(conj M.a*(boundaryPair M u).2).im) (𝓝[>] (0:ℝ)) (𝓝 ω):=by
  have A:=boundary_source2 M;have B:=boundary_canon2 M
  have C: Tendsto (fun u=>conj (((boundaryPair M u).1-M.a)/(us (narrow ω h) u:ℂ)^2)*
        ((us (narrow ω h) u:ℂ)^2*(boundaryPair M u).2)) (𝓝[>] (0:ℝ))
        (𝓝 (conj (M.a*(alpha ω:ℂ))*(M.a*2*(alpha ω:ℂ)))):=
    (continuous_conj.continuousAt.tendsto.comp A).mul B
  have I0:=continuous_im.continuousAt.tendsto.comp C
  have z:(conj (M.a*(alpha ω:ℂ))*(M.a*2*(alpha ω:ℂ))).im=0:=by
    simp [Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im];ring
  rw [z] at I0
  have D:=(tendsto_const_nhds (x:=ω)).sub I0
  simp only [sub_zero] at D
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with u p q
  have e:=boundary_flux M ⟨p,q.le⟩
  nth_rw 1 [←e]
  unfold pairFlux
  simp only [Function.comp_apply]
  have r:(us (narrow ω h) u:ℂ)≠0:=ofReal_ne_zero.mpr (us_pos _ p).ne'
  have a:conj (((boundaryPair M u).1-M.a)/(us (narrow ω h) u:ℂ)^2)*
      ((us (narrow ω h) u:ℂ)^2*(boundaryPair M u).2)=conj ((boundaryPair M u).1-M.a)*(boundaryPair M u).2:=by
    rw [map_div₀,map_pow,Complex.conj_ofReal];field_simp [r] <;>ring
  rw [a,map_sub,sub_mul,Complex.sub_im];ring
theorem source_normalized_absorption {ω:ℝ} {h:0<ω} (M:Scattering ω h):
    Tendsto (fun u=>((boundaryPair M u).2/M.a).im) (𝓝[>] (0:ℝ)) (𝓝 (ω/‖M.a‖^2)) ∧ 0<ω/‖M.a‖^2:=by
  have p:0<‖M.a‖:=norm_pos_iff.mpr (scattering_source_ne M)
  refine ⟨?_,div_pos h (pow_pos p _)⟩
  have D:=(finite_im_current M).div_const (‖M.a‖^2)
  apply D.congr';filter_upwards with u
  rw [Complex.div_im,Complex.normSq_eq_norm_sq]
  simp [Complex.mul_im,Complex.conj_re,Complex.conj_im];ring
#print axioms scattering_source_ne
#print axioms finite_im_current
#print axioms source_normalized_absorption
end AdS5CFT4.Gauge.ShearSpectral.RealFrequency

