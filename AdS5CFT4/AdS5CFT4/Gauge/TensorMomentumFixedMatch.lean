import AdS5CFT4.Gauge.TensorMomentumFixedHorizon
import AdS5CFT4.Gauge.TensorMomentumFiniteResponse
/-! Match an arbitrary fixed-band weighted horizon solution to the
independent actual finite-k UV modes. The UV Wronskian four is proved
for the original k-dependent equation (not a vacuum analogue). -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Complex Real Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
structure KFixedMatch (k:ℝ) (q:ℂ) (J:KFixedJost k q) where
  e:ℂ
  eff:e^2=q^2+(k:ℂ)^2
  S:X
  N:X
  lawS:Law 4 (uvDataK e k J.band 1 0) S
  lawN:Law 4 (uvDataK e k J.band 0 1) N
  a:ℂ
  b:ℂ
  matching:a•uvPairC e J.band 1 S 1+b•uvPairC e J.band 0 N 1=kFixedHorPair J 0
def makeKFixedMatch {k:ℝ} {q e:ℂ} (J:KFixedJost k q) (eff:e^2=q^2+(k:ℂ)^2) {S N:X}
    (A:Law 4 (uvDataK e k J.band 1 0) S) (D:Law 4 (uvDataK e k J.band 0 1) N):KFixedMatch k q J:=
  ⟨e,eff,S,N,A,D,uvDet (kFixedHorPair J 0) (uvPairC e J.band 0 N 1)/4,
    uvDet (uvPairC e J.band 1 S 1) (kFixedHorPair J 0)/4,
    (cramer_uv _ _ _ (uv_basis_detK A D eff)).symm⟩
def kFixedBoundary {k:ℝ} {q:ℂ} {J:KFixedJost k q} (M:KFixedMatch k q J) (u:ℝ):UP:=
  M.a•uvPairC M.e J.band 1 M.S u+M.b•uvPairC M.e J.band 0 M.N u
theorem kFixedBoundary_row {k:ℝ} {q:ℂ} {J:KFixedJost k q} (M:KFixedMatch k q J):
    uvSolvesK q k J.band (kFixedBoundary M):=uvLinearK M.a M.b (uvPairK_d M.lawS M.eff) (uvPairK_d M.lawN M.eff)
theorem kFixedBoundary_cont {k:ℝ} {q:ℂ} {J:KFixedJost k q} (M:KFixedMatch k q J) {u:ℝ} (p:0<u):
    ContinuousAt (kFixedBoundary M) u:=
  ((uvPairC_contAt M.e J.band 1 M.S p).const_smul M.a).add ((uvPairC_contAt M.e J.band 0 M.N p).const_smul M.b)
theorem kFixedBoundary_source {k:ℝ} {q:ℂ} {J:KFixedJost k q} (M:KFixedMatch k q J):
    Tendsto (fun u=>(kFixedBoundary M u).1) (𝓝[>] (0:ℝ)) (𝓝 M.a):=by
  have C:=((uTensorC_limit M.e J.band 1 M.S).const_mul M.a).add ((uTensorC_limit M.e J.band 0 M.N).const_mul M.b)
  simp only [mul_one,mul_zero,add_zero] at C
  exact C
theorem kFixedBoundary_source2 {k:ℝ} {q:ℂ} {J:KFixedJost k q} (M:KFixedMatch k q J):
    Tendsto (fun u=>((kFixedBoundary M u).1-M.a)/(us J.band u:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (M.a*alphaC M.e)):=by
  have C:=((uTensorK2_limit M.lawS).const_mul M.a).add ((uTensorK2_limit M.lawN).const_mul M.b)
  simp only [one_mul,zero_mul,mul_zero,add_zero] at C
  apply C.congr'
  filter_upwards with u
  unfold kFixedBoundary uvPairC;simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,sub_zero]
  ring
theorem kFixedBoundary_canon2 {k:ℝ} {q:ℂ} {J:KFixedJost k q} (M:KFixedMatch k q J):
    Tendsto (fun u=>(us J.band u:ℂ)^2*(kFixedBoundary M u).2) (𝓝[>] (0:ℝ)) (𝓝 (M.a*2*alphaC M.e)):=by
  have C:=((uCanonK2_limit M.lawS).const_mul M.a).add ((uCanonK2_limit M.lawN).const_mul M.b)
  simp only [mul_one,mul_zero,add_zero] at C
  convert C using 1
  · funext u;unfold kFixedBoundary uvPairC;simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul];ring
  · ring
#print axioms kFixedBoundary_row
#print axioms kFixedBoundary_source2
end AdS5CFT4.Gauge.TensorMomentum
