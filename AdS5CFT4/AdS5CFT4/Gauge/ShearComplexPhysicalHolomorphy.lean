import AdS5CFT4.Gauge.ShearComplexMatchAnalytic
import AdS5CFT4.Gauge.ShearComplexFixedUniqueness
/-! Genuine complex-frequency holomorphy of the physical canonical
finite response. Use fixed-band Banach-holomorphic ingoing and UV
solutions near every interior frequency. Their original radial charts
match; uniqueness identifies the resulting analytic response with the
actual adaptive-band physical choice. No causal dispersion contour or
real-axis decay is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set Filter RealFrequency
open AdS5CFT4.Gauge.BulkSound (S extn)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology ContDiff
theorem narrow_nearby {q:ℂ} (h:0<q.re):
    ∀ᶠ z in 𝓝 q, ∃p:0<z.re,‖scatterOperator (cBand q h) z‖<1:=by
  have b:∀ᶠ z in 𝓝 q,q.re/2<z.re:=Complex.continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [b] with z a
  have p:0<z.re:=by linarith
  refine ⟨p,(scatterOperator_bound p _).trans_lt ?_⟩
  have w:=narrow_bound h
  have j:0<‖z‖:=norm_pos_iff.mpr (q_ne p)
  apply (div_lt_one j).mpr
  linarith [re_norm p,show width (cBand q h)≤q.re/100 from w]
theorem horizon_nearby_law {q:ℂ} (h:0<q.re):
    ∀ᶠ z in 𝓝 q,∃p:0<z.re,∀t∈Icc (0:ℝ) 1,
      extn (localMode (cBand q h) z) t=1+scatterC z (cBand q h) (localMode (cBand q h) z) t:=by
  filter_upwards [narrow_nearby h] with z H
  obtain ⟨p,b⟩:=H
  exact ⟨p,fun t ht=>localMode_law _ p b ht⟩
def actualResponse (q:ℂ):ℂ:=if h:0<q.re then
    betaC q+4*(matchingC q h).b/(matchingC q h).a else 0
def matchA (B:Band) (N:ℂ→X) (q:ℂ):ℂ:=uvDet (seamHor B q) (uvPairC q B 0 (N q) 1)/4
def matchB (B:Band) (S:ℂ→X) (q:ℂ):ℂ:=uvDet (uvPairC q B 1 (S q) 1) (seamHor B q)/4
theorem actual_response_local {q:ℂ} (h:0<q.re):
    ∃B:Band,∃S N:ℂ→X,
      ContDiffAt ℂ ω (matchA B N) q ∧ ContDiffAt ℂ ω (matchB B S) q ∧
      matchA B N q≠0 ∧
      actualResponse =ᶠ[𝓝 q] (fun z=>betaC z+4*matchB B S z/matchA B N z):=by
  let B:=cBand q h
  obtain ⟨σ,A,LA⟩:=uv_holomorphic_family B 1 0 q
  obtain ⟨τ,D,LD⟩:=uv_holomorphic_family B 0 1 q
  let S:ℂ→X:=fun z=>sol 4 σ (uvDataC z B 1 0)
  let N:ℂ→X:=fun z=>sol 4 τ (uvDataC z B 0 1)
  obtain ⟨_,pq⟩:=(narrow_nearby h).self_of_nhds
  have M:=localMode_holo_fixed h B pq
  have J:=seam_horizon_holo B h M
  have AH:ContDiffAt ℂ ω (matchA B N) q:=(determinant_holo J (seam_uv_holo B 0 D)).div_const 4
  have BH:ContDiffAt ℂ ω (matchB B S) q:=(determinant_holo (seam_uv_holo B 1 A) J).div_const 4
  have E:∀ᶠ z in 𝓝 q,∃p:0<z.re,∃K:FixedJost z, K.band=B ∧
       ∃F:FixedMatch z K, F.a=matchA B N z ∧ F.b=matchB B S z:=by
    filter_upwards [horizon_nearby_law h,LA,LD] with z H U V
    obtain ⟨p,law⟩:=H
    let K:FixedJost z:=⟨p,B,localMode B z,law⟩
    let F:=makeFixedMatch K U V
    have e:seamHor B z=fixedHorPair K 0:=seam_horizon_actual K rfl
    refine ⟨p,K,rfl,F,?_,?_⟩
    · unfold matchA F makeFixedMatch;rw [e]
    · unfold matchB F makeFixedMatch;rw [e]
  obtain ⟨p,K,b,F,a,_⟩:=E.self_of_nhds
  have nz:matchA B N q≠0:=by rw [←a];exact fixedSource_ne F
  refine ⟨B,S,N,AH,BH,nz,?_⟩
  filter_upwards [E] with z H
  obtain ⟨p,K,b,F,a,c⟩:=H
  unfold actualResponse;rw [dif_pos K.pos,←a,←c]
  exact (finite_response_chart_independent F (matchingC z K.pos)).symm
theorem actual_response_holomorphic {q:ℂ} (h:0<q.re):ContDiffAt ℂ ω actualResponse q:=by
  obtain ⟨B,S,N,A,D,n,E⟩:=actual_response_local h
  have V:ContDiffAt ℂ ω (fun z=>betaC z+4*matchB B S z/matchA B N z) q:=
    (beta_holo q).add ((contDiffAt_const.mul D).div A n)
  exact V.congr_of_eventuallyEq E
theorem retarded_response_holomorphic {w:ℂ} (h:0<w.im):
    ContDiffAt ℂ ω (fun z=>actualResponse (-I*z)) w:=by
  have p:0<(-I*w).re:=by simp [Complex.mul_re];exact h
  exact (actual_response_holomorphic p).comp w (contDiffAt_const.mul contDiffAt_id)
#print axioms actual_response_holomorphic
#print axioms retarded_response_holomorphic
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

