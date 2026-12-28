import AdS5CFT4.Gauge.ShearComplexFixedHorizon
import AdS5CFT4.Gauge.ShearComplexMatching
/-! Match arbitrary fixed-band complex damped Volterra data to the
actual regular source and normalizable UV solutions. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter RealFrequency
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
def fixedHorPair {ω:ℂ} (J:FixedJost ω) (t:ℝ):UP:=(fixedTensor J t,fixedCanonical J t)
structure FixedMatch (ω:ℂ) (J:FixedJost ω) where
  S:X
  N:X
  lawS:Law 4 (uvDataC ω J.band 1 0) S
  lawN:Law 4 (uvDataC ω J.band 0 1) N
  a:ℂ
  b:ℂ
  matching:a•uvPairC ω J.band 1 S 1+b•uvPairC ω J.band 0 N 1=fixedHorPair J 0
def makeFixedMatch {ω:ℂ} (J:FixedJost ω) {S N:X}
    (A:Law 4 (uvDataC ω J.band 1 0) S) (D:Law 4 (uvDataC ω J.band 0 1) N):FixedMatch ω J:=
  ⟨S,N,A,D,uvDet (fixedHorPair J 0) (uvPairC ω J.band 0 N 1)/4,
    uvDet (uvPairC ω J.band 1 S 1) (fixedHorPair J 0)/4,
    (cramer_uv _ _ _ (uv_basis_detC A D)).symm⟩
def fixedBoundaryPair {ω:ℂ} {J:FixedJost ω} (M:FixedMatch ω J) (u:ℝ):UP:=
  M.a•uvPairC ω J.band 1 M.S u+M.b•uvPairC ω J.band 0 M.N u
theorem fixedBoundary_solves {ω:ℂ} {J:FixedJost ω} (M:FixedMatch ω J):
    uvSolvesC ω J.band (fixedBoundaryPair M):=uvLinearC M.a M.b (uvPairC_d M.lawS) (uvPairC_d M.lawN)
theorem fixedBoundary_cont {ω:ℂ} {J:FixedJost ω} (M:FixedMatch ω J) {u:ℝ} (p:0<u):
    ContinuousAt (fixedBoundaryPair M) u:=
  ((uvPairC_contAt ω J.band 1 M.S p).const_smul M.a).add ((uvPairC_contAt ω J.band 0 M.N p).const_smul M.b)
theorem fixedBoundary_source {ω:ℂ} {J:FixedJost ω} (M:FixedMatch ω J):
    Tendsto (fun u=>(fixedBoundaryPair M u).1) (𝓝[>] (0:ℝ)) (𝓝 M.a):=by
  have C:=((uTensorC_limit ω J.band 1 M.S).const_mul M.a).add ((uTensorC_limit ω J.band 0 M.N).const_mul M.b)
  simp only [mul_one,mul_zero,add_zero] at C
  exact C
theorem fixedBoundary_source2 {ω:ℂ} {J:FixedJost ω} (M:FixedMatch ω J):
    Tendsto (fun u=>((fixedBoundaryPair M u).1-M.a)/(us J.band u:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (M.a*alphaC ω)):=by
  have C:=((uTensorC2_limit M.lawS).const_mul M.a).add ((uTensorC2_limit M.lawN).const_mul M.b)
  simp only [one_mul,zero_mul,mul_zero,add_zero] at C
  apply C.congr'
  filter_upwards with u
  unfold fixedBoundaryPair uvPairC;simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,sub_zero]
  ring
theorem fixedBoundary_canon2 {ω:ℂ} {J:FixedJost ω} (M:FixedMatch ω J):
    Tendsto (fun u=>(us J.band u:ℂ)^2*(fixedBoundaryPair M u).2) (𝓝[>] (0:ℝ)) (𝓝 (M.a*2*alphaC ω)):=by
  have C:=((uCanonC2_limit M.lawS).const_mul M.a).add ((uCanonC2_limit M.lawN).const_mul M.b)
  simp only [mul_one,mul_zero,add_zero] at C
  convert C using 1
  · funext u;unfold fixedBoundaryPair uvPairC;simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul];ring
  · ring
#print axioms fixedBoundary_source2
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
