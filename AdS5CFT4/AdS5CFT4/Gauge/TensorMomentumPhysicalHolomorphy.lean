import AdS5CFT4.Gauge.TensorMomentumSeamAnalytic
import AdS5CFT4.Gauge.TensorMomentumFixedUniqueness
/-! Holomorphy of the actual normalized finite thermal tensor response
at arbitrary fixed REAL spatial momentum. Fixed-band holomorphic
solutions are genuinely glued to the original radial rows; the
weighted work argument identifies them with the adaptive physical
solution. No claim about full lower-plane QNM completeness. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology ContDiff
theorem kMatching_nearby_law (k:ℝ) {q:ℂ} (h:0<q.re):
    ∀ᶠ z in 𝓝 q,∃p:0<z.re,∀t∈Icc (0:ℝ) 1,
      extn (fixedTensorMode k (narrowK k q h) z) t=
        1+scatterC z (narrowK k q h) (weightMap k (narrowK k q h)*fixedTensorMode k (narrowK k q h) z) t:=by
  filter_upwards [fixed_kMode_nearby k h] with z H
  obtain ⟨p,b⟩:=H
  exact ⟨p,fun t ht=>fixed_kMode_law p k _ b ht⟩
def actualKResponse (k:ℝ) (q:ℂ):ℂ:=if h:0<q.re then
    betaC (matchK k q h).e+4*(matchK k q h).b/(matchK k q h).a else 0
def kMatchA (k:ℝ) (B:Band) (N:ℂ→X) (q:ℂ):ℂ:=
  uvDet (kSeamHor k B q) (uvPairC (effRoot k q) B 0 (N q) 1)/4
def kMatchB (k:ℝ) (B:Band) (S:ℂ→X) (q:ℂ):ℂ:=
  uvDet (uvPairC (effRoot k q) B 1 (S q) 1) (kSeamHor k B q)/4
theorem actual_kResponse_local (k:ℝ) {q:ℂ} (h:0<q.re):
    ∃B:Band,∃S N:ℂ→X,
      ContDiffAt ℂ ω (kMatchA k B N) q ∧ ContDiffAt ℂ ω (kMatchB k B S) q ∧
      kMatchA k B N q≠0 ∧
      actualKResponse k =ᶠ[𝓝 q] (fun z=>betaC (effRoot k z)+4*kMatchB k B S z/kMatchA k B N z):=by
  let B:=narrowK k q h
  obtain ⟨σ,A,LA⟩:=uv_K_holomorphic_family B k 1 0 h
  obtain ⟨τ,D,LD⟩:=uv_K_holomorphic_family B k 0 1 h
  let S:ℂ→X:=fun z=>sol 4 σ (uvDataK (effRoot k z) k B 1 0)
  let N:ℂ→X:=fun z=>sol 4 τ (uvDataK (effRoot k z) k B 0 1)
  obtain ⟨_,pq⟩:=(fixed_kMode_nearby k h).self_of_nhds
  have M:=fixedTensorMode_holo h k B pq
  have J:=kSeam_horizon_holo k B h M
  have AH:ContDiffAt ℂ ω (kMatchA k B N) q:=(determinant_holo J (kSeam_uv_holo k B 0 h D)).div_const 4
  have BH:ContDiffAt ℂ ω (kMatchB k B S) q:=(determinant_holo (kSeam_uv_holo k B 1 h A) J).div_const 4
  have E:∀ᶠ z in 𝓝 q,∃K:KFixedJost k z, K.band=B ∧
       ∃F:KFixedMatch k z K, F.a=kMatchA k B N z ∧ F.b=kMatchB k B S z ∧ F.e=effRoot k z:=by
    filter_upwards [kMatching_nearby_law k h,LA,LD] with z H U V
    obtain ⟨p,law⟩:=H
    let K:KFixedJost k z:=⟨p,B,fixedTensorMode k B z,law⟩
    let F:=makeKFixedMatch K (effRoot_sq k p) U V
    have e:kSeamHor k B z=kFixedHorPair K 0:=kSeam_horizon_actual K rfl
    refine ⟨K,rfl,F,?_,?_,rfl⟩
    · unfold kMatchA F makeKFixedMatch;rw [e]
    · unfold kMatchB F makeKFixedMatch;rw [e]
  obtain ⟨K,b,F,a,_,_⟩:=E.self_of_nhds
  have nz:kMatchA k B N q≠0:=by rw [←a];exact kFixedSource_ne F
  refine ⟨B,S,N,AH,BH,nz,?_⟩
  filter_upwards [E] with z H
  obtain ⟨K,b,F,a,c,e⟩:=H
  unfold actualKResponse;rw [dif_pos K.pos,←a,←c,←e]
  exact (kFinite_chart_independent F (matchK k z K.pos)).symm
theorem actual_kResponse_holomorphic (k:ℝ) {q:ℂ} (h:0<q.re):
    ContDiffAt ℂ ω (actualKResponse k) q:=by
  obtain ⟨B,S,N,A,D,n,E⟩:=actual_kResponse_local k h
  have V:ContDiffAt ℂ ω (fun z=>betaC (effRoot k z)+4*kMatchB k B S z/kMatchA k B N z) q:=
    ((beta_holo _).comp q (effRoot_holo k h)).add ((contDiffAt_const.mul D).div A n)
  exact V.congr_of_eventuallyEq E
theorem tensor_retarded_holomorphic (k:ℝ) {w:ℂ} (h:0<w.im):
    ContDiffAt ℂ ω (fun z=>actualKResponse k (-I*z)) w:=by
  have p:0<(-I*w).re:=by simp [Complex.mul_re];exact h
  exact (actual_kResponse_holomorphic k p).comp w (contDiffAt_const.mul contDiffAt_id)
#print axioms actual_kResponse_holomorphic
#print axioms tensor_retarded_holomorphic
end AdS5CFT4.Gauge.TensorMomentum
