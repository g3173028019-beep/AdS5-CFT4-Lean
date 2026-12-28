import AdS5CFT4.Gauge.TensorZeroHorizon
/-! At true static frequency match the regular horizon-one solution
to the actual q=0 finite-k UV basis via the exact Wronskian four. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
structure ZeroMatch (k:ℝ) (B:Band) where
  contract:‖zeroTensorOp k B‖<1
  S:X
  N:X
  lawS:Law 4 (uvDataK (k:ℂ) k B 1 0) S
  lawN:Law 4 (uvDataK (k:ℂ) k B 0 1) N
  a:ℂ
  b:ℂ
  matching:a•uvPairC (k:ℂ) B 1 S 1+b•uvPairC (k:ℂ) B 0 N 1=zeroHorPair k B 0
def makeZeroMatch {k:ℝ} {B:Band} (p:‖zeroTensorOp k B‖<1) {S N:X}
    (A:Law 4 (uvDataK (k:ℂ) k B 1 0) S) (D:Law 4 (uvDataK (k:ℂ) k B 0 1) N):ZeroMatch k B:=
  ⟨p,S,N,A,D,uvDet (zeroHorPair k B 0) (uvPairC (k:ℂ) B 0 N 1)/4,
    uvDet (uvPairC (k:ℂ) B 1 S 1) (zeroHorPair k B 0)/4,
    (cramer_uv _ _ _ (uv_basis_detK A D (q:=(0:ℂ)) (by simp))).symm⟩
def zeroBoundary {k:ℝ} {B:Band} (M:ZeroMatch k B) (u:ℝ):UP:=
  M.a•uvPairC (k:ℂ) B 1 M.S u+M.b•uvPairC (k:ℂ) B 0 M.N u
theorem zeroBoundary_row {k:ℝ} {B:Band} (M:ZeroMatch k B):
    uvSolvesK 0 k B (zeroBoundary M):=uvLinearK M.a M.b (uvPairK_d M.lawS (by simp)) (uvPairK_d M.lawN (by simp))
theorem zeroBoundary_cont {k:ℝ} {B:Band} (M:ZeroMatch k B) {u:ℝ} (p:0<u):
    ContinuousAt (zeroBoundary M) u:=
  ((uvPairC_contAt (k:ℂ) B 1 M.S p).const_smul M.a).add ((uvPairC_contAt (k:ℂ) B 0 M.N p).const_smul M.b)
theorem zeroBoundary_source {k:ℝ} {B:Band} (M:ZeroMatch k B):
    Tendsto (fun u=>(zeroBoundary M u).1) (𝓝[>] (0:ℝ)) (𝓝 M.a):=by
  have C:=((uTensorC_limit (k:ℂ) B 1 M.S).const_mul M.a).add ((uTensorC_limit (k:ℂ) B 0 M.N).const_mul M.b)
  simp only [mul_one,mul_zero,add_zero] at C;exact C
theorem zeroBoundary_source2 {k:ℝ} {B:Band} (M:ZeroMatch k B):
    Tendsto (fun u=>((zeroBoundary M u).1-M.a)/(us B u:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (M.a*alphaC (k:ℂ))):=by
  have C:=((uTensorK2_limit M.lawS).const_mul M.a).add ((uTensorK2_limit M.lawN).const_mul M.b)
  simp only [one_mul,zero_mul,mul_zero,add_zero] at C
  apply C.congr'
  filter_upwards with u
  unfold zeroBoundary uvPairC;simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,sub_zero];ring
theorem zeroBoundary_canon2 {k:ℝ} {B:Band} (M:ZeroMatch k B):
    Tendsto (fun u=>(us B u:ℂ)^2*(zeroBoundary M u).2) (𝓝[>] (0:ℝ)) (𝓝 (M.a*2*alphaC (k:ℂ))):=by
  have C:=((uCanonK2_limit M.lawS).const_mul M.a).add ((uCanonK2_limit M.lawN).const_mul M.b)
  simp only [mul_one,mul_zero,add_zero] at C
  convert C using 1
  · funext u;unfold zeroBoundary uvPairC;simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul];ring
  · ring
#print axioms zeroBoundary_row
end AdS5CFT4.Gauge.TensorMomentum.Static
