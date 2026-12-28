import AdS5CFT4.Gauge.ShearComplexUVTransfer
import AdS5CFT4.Gauge.ShearComplexJostTransform
/-! Match the actual damped horizon solution to both independently
constructed UV solutions in the original canonical variables. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter RealFrequency
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
def horPairC (ω:ℂ) (h:0<ω.re) (t:ℝ):UP:=(tensorC ω h t,canonicalC ω h t)
structure ComplexMatching (ω:ℂ) (h:0<ω.re) where
  S:X
  N:X
  lawS:Law 4 (uvDataC ω (cBand ω h) 1 0) S
  lawN:Law 4 (uvDataC ω (cBand ω h) 0 1) N
  a:ℂ
  b:ℂ
  matching:a•uvPairC ω (cBand ω h) 1 S 1+b•uvPairC ω (cBand ω h) 0 N 1=horPairC ω h 0
theorem matchingC_exists (ω:ℂ) (h:0<ω.re):Nonempty (ComplexMatching ω h):=by
  let B:=cBand ω h
  obtain ⟨S,A⟩:=uv_law_existsC ω B 1 0
  obtain ⟨N,D⟩:=uv_law_existsC ω B 0 1
  have e:=uv_basis_detC A D
  let W:=horPairC ω h 0
  let a:=uvDet W (uvPairC ω B 0 N 1)/4
  let b:=uvDet (uvPairC ω B 1 S 1) W/4
  exact ⟨⟨S,N,A,D,a,b,(cramer_uv _ _ _ e).symm⟩⟩
def matchingC (ω:ℂ) (h:0<ω.re):ComplexMatching ω h:=Classical.choice (matchingC_exists ω h)
def boundaryPairC {ω:ℂ} {h:0<ω.re} (M:ComplexMatching ω h) (u:ℝ):UP:=
  M.a•uvPairC ω (cBand ω h) 1 M.S u+M.b•uvPairC ω (cBand ω h) 0 M.N u
theorem boundary_solvesC {ω:ℂ} {h:0<ω.re} (M:ComplexMatching ω h):
    uvSolvesC ω (cBand ω h) (boundaryPairC M):=uvLinearC M.a M.b (uvPairC_d M.lawS) (uvPairC_d M.lawN)
theorem boundary_contC {ω:ℂ} {h:0<ω.re} (M:ComplexMatching ω h) {u:ℝ} (p:0<u):
    ContinuousAt (boundaryPairC M) u:=
  ((uvPairC_contAt ω (cBand ω h) 1 M.S p).const_smul M.a).add ((uvPairC_contAt ω (cBand ω h) 0 M.N p).const_smul M.b)
theorem boundary_sourceC {ω:ℂ} {h:0<ω.re} (M:ComplexMatching ω h):
    Tendsto (fun u=>(boundaryPairC M u).1) (𝓝[>] (0:ℝ)) (𝓝 M.a):=by
  have C:=((uTensorC_limit ω (cBand ω h) 1 M.S).const_mul M.a).add ((uTensorC_limit ω (cBand ω h) 0 M.N).const_mul M.b)
  simp only [mul_one,mul_zero,add_zero] at C
  exact C
theorem boundary_sourceC2 {ω:ℂ} {h:0<ω.re} (M:ComplexMatching ω h):
    Tendsto (fun u=>((boundaryPairC M u).1-M.a)/(us (cBand ω h) u:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (M.a*alphaC ω)):=by
  have C:=((uTensorC2_limit M.lawS).const_mul M.a).add ((uTensorC2_limit M.lawN).const_mul M.b)
  simp only [one_mul,zero_mul,mul_zero,add_zero] at C
  apply C.congr'
  filter_upwards with u
  unfold boundaryPairC uvPairC;simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,sub_zero]
  ring
theorem boundary_canon2C {ω:ℂ} {h:0<ω.re} (M:ComplexMatching ω h):
    Tendsto (fun u=>(us (cBand ω h) u:ℂ)^2*(boundaryPairC M u).2) (𝓝[>] (0:ℝ)) (𝓝 (M.a*2*alphaC ω)):=by
  have C:=((uCanonC2_limit M.lawS).const_mul M.a).add ((uCanonC2_limit M.lawN).const_mul M.b)
  simp only [mul_one,mul_zero,add_zero] at C
  convert C using 1
  · funext u;unfold boundaryPairC uvPairC;simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul];ring
  · ring
#print axioms matchingC_exists
#print axioms boundary_sourceC2
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
