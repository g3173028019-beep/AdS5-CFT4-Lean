import AdS5CFT4.Gauge.ShearEuclUVTransfer
import AdS5CFT4.Gauge.ShearEuclJostTransform
/-! Match the actual damped horizon solution to both independently
constructed UV solutions in the original canonical variables. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Complex Real Set Filter RealFrequency
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
def horPairE (ω:ℝ) (h:0<ω) (t:ℝ):UP:=(tensorE ω h t,canonicalE ω h t)
structure EuclMatching (ω:ℝ) (h:0<ω) where
  S:X
  N:X
  lawS:Law 4 (uvDataE ω (narrow ω h) 1 0) S
  lawN:Law 4 (uvDataE ω (narrow ω h) 0 1) N
  a:ℂ
  b:ℂ
  matching:a•uvPairE ω (narrow ω h) 1 S 1+b•uvPairE ω (narrow ω h) 0 N 1=horPairE ω h 0
theorem matchingE_exists (ω:ℝ) (h:0<ω):Nonempty (EuclMatching ω h):=by
  let B:=narrow ω h
  obtain ⟨S,A⟩:=uv_law_existsE ω B 1 0
  obtain ⟨N,D⟩:=uv_law_existsE ω B 0 1
  have e:=uv_basis_detE A D
  let W:=horPairE ω h 0
  let a:=uvDet W (uvPairE ω B 0 N 1)/4
  let b:=uvDet (uvPairE ω B 1 S 1) W/4
  exact ⟨⟨S,N,A,D,a,b,(cramer_uv _ _ _ e).symm⟩⟩
def matchingE (ω:ℝ) (h:0<ω):EuclMatching ω h:=Classical.choice (matchingE_exists ω h)
def boundaryPairE {ω:ℝ} {h:0<ω} (M:EuclMatching ω h) (u:ℝ):UP:=
  M.a•uvPairE ω (narrow ω h) 1 M.S u+M.b•uvPairE ω (narrow ω h) 0 M.N u
theorem boundary_solvesE {ω:ℝ} {h:0<ω} (M:EuclMatching ω h):
    uvSolvesE ω (narrow ω h) (boundaryPairE M):=uvLinearE M.a M.b (uvPairE_d M.lawS) (uvPairE_d M.lawN)
theorem boundary_contE {ω:ℝ} {h:0<ω} (M:EuclMatching ω h) {u:ℝ} (p:0<u):
    ContinuousAt (boundaryPairE M) u:=
  ((uvPairE_contAt ω (narrow ω h) 1 M.S p).const_smul M.a).add ((uvPairE_contAt ω (narrow ω h) 0 M.N p).const_smul M.b)
theorem boundary_sourceE {ω:ℝ} {h:0<ω} (M:EuclMatching ω h):
    Tendsto (fun u=>(boundaryPairE M u).1) (𝓝[>] (0:ℝ)) (𝓝 M.a):=by
  have C:=((uTensorE_limit ω (narrow ω h) 1 M.S).const_mul M.a).add ((uTensorE_limit ω (narrow ω h) 0 M.N).const_mul M.b)
  simp only [mul_one,mul_zero,add_zero] at C
  exact C
theorem boundary_sourceE2 {ω:ℝ} {h:0<ω} (M:EuclMatching ω h):
    Tendsto (fun u=>((boundaryPairE M u).1-M.a)/(us (narrow ω h) u:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (M.a*(-(alpha ω:ℂ)))):=by
  have C:=((uTensorE2_limit M.lawS).const_mul M.a).add ((uTensorE2_limit M.lawN).const_mul M.b)
  simp only [one_mul,zero_mul,mul_zero,add_zero] at C
  apply C.congr'
  filter_upwards with u
  unfold boundaryPairE uvPairE;simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,sub_zero]
  ring
theorem boundary_canon2E {ω:ℝ} {h:0<ω} (M:EuclMatching ω h):
    Tendsto (fun u=>(us (narrow ω h) u:ℂ)^2*(boundaryPairE M u).2) (𝓝[>] (0:ℝ)) (𝓝 (M.a*(-2)*(alpha ω:ℂ))):=by
  have C:=((uCanonE2_limit M.lawS).const_mul M.a).add ((uCanonE2_limit M.lawN).const_mul M.b)
  simp only [mul_one,mul_zero,add_zero] at C
  convert C using 1
  · funext u;unfold boundaryPairE uvPairE;simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul];ring
  · ring
#print axioms matchingE_exists
#print axioms boundary_sourceE2
end AdS5CFT4.Gauge.ShearSpectral.Euclidean
