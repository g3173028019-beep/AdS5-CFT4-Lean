import AdS5CFT4.Gauge.TensorMomentumRealHorizon
import AdS5CFT4.Gauge.TensorMomentumUVTransfer
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! Genuine oscillatory finite-k horizon data matched into the actual
UV Euler family using the independent original UV Wronskian. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Complex Real Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
structure RKMatching (k:ℝ) (ω:ℝ) (h:0<ω) where
  e:ℂ
  eff:e^2=(-I*(ω:ℂ))^2+(k:ℂ)^2
  S:X
  N:X
  lawS:Law 4 (uvDataK e k (narrowRealK k ω h) 1 0) S
  lawN:Law 4 (uvDataK e k (narrowRealK k ω h) 0 1) N
  a:ℂ
  b:ℂ
  matching:a•uvPairC e (narrowRealK k ω h) 1 S 1+b•uvPairC e (narrowRealK k ω h) 0 N 1=rkHorPair k ω h 0
theorem matchRK_exists (k:ℝ) (ω:ℝ) (h:0<ω):Nonempty (RKMatching k ω h):=by
  let B:=narrowRealK k ω h
  obtain ⟨e,eff⟩:=IsAlgClosed.exists_pow_nat_eq ((-I*(ω:ℂ))^2+(k:ℂ)^2) (n:=2) (by norm_num)
  obtain ⟨S,A⟩:=uv_law_existsK e k B 1 0
  obtain ⟨N,D⟩:=uv_law_existsK e k B 0 1
  have det:=uv_basis_detK A D eff
  let W:=rkHorPair k ω h 0
  let a:=uvDet W (uvPairC e B 0 N 1)/4
  let b:=uvDet (uvPairC e B 1 S 1) W/4
  exact ⟨⟨e,eff,S,N,A,D,a,b,(cramer_uv _ _ _ det).symm⟩⟩
def matchRK (k:ℝ) (ω:ℝ) (h:0<ω):RKMatching k ω h:=Classical.choice (matchRK_exists k ω h)
def rkBoundaryPair {k:ℝ} {ω:ℝ} {h:0<ω} (M:RKMatching k ω h) (u:ℝ):UP:=
  M.a•uvPairC M.e (narrowRealK k ω h) 1 M.S u+M.b•uvPairC M.e (narrowRealK k ω h) 0 M.N u
theorem rkBoundary_row {k:ℝ} {ω:ℝ} {h:0<ω} (M:RKMatching k ω h):
    uvSolvesK (-I*(ω:ℂ)) k (narrowRealK k ω h) (rkBoundaryPair M):=
  uvLinearK M.a M.b (uvPairK_d M.lawS M.eff) (uvPairK_d M.lawN M.eff)
theorem rkBoundary_cont {k:ℝ} {ω:ℝ} {h:0<ω} (M:RKMatching k ω h) {u:ℝ} (p:0<u):
    ContinuousAt (rkBoundaryPair M) u:=
  ((uvPairC_contAt M.e (narrowRealK k ω h) 1 M.S p).const_smul M.a).add
    ((uvPairC_contAt M.e (narrowRealK k ω h) 0 M.N p).const_smul M.b)
theorem rkBoundary_source {k:ℝ} {ω:ℝ} {h:0<ω} (M:RKMatching k ω h):
    Tendsto (fun u=>(rkBoundaryPair M u).1) (𝓝[>] (0:ℝ)) (𝓝 M.a):=by
  have C:=((uTensorC_limit M.e (narrowRealK k ω h) 1 M.S).const_mul M.a).add
    ((uTensorC_limit M.e (narrowRealK k ω h) 0 M.N).const_mul M.b)
  simp only [mul_one,mul_zero,add_zero] at C;exact C
def rkUVChart {k:ℝ} {ω:ℝ} {h:0<ω} (M:RKMatching k ω h) (s:ℝ):UP:=
  rkBoundaryPair M (s/(narrowRealK k ω h).a)
theorem rkUVChart_row {k:ℝ} {ω:ℝ} {h:0<ω} (M:RKMatching k ω h) {s:ℝ} (p:s∈Ioo (0:ℝ) (narrowRealK k ω h).a):
    HasDerivAt (rkUVChart M) (canonicalRow (-I*(ω:ℂ)) k s (rkUVChart M s)) s:=by
  let B:=narrowRealK k ω h
  have a:0<B.a:=band_a_pos B
  have U:s/B.a∈Ioo (0:ℝ) 1:=⟨div_pos p.1 a,(div_lt_one a).mpr p.2⟩
  have tD:HasDerivAt (fun x:ℝ=>x/B.a) (1/B.a) s:=by simpa using (hasDerivAt_id' s).div_const B.a
  have D:HasDerivAt (rkUVChart M) _ s:=(rkBoundary_row M (s/B.a) U).scomp_of_eq s tD (by rfl)
  apply D.congr_deriv
  have r:us B (s/B.a)=s:=by unfold us;field_simp [a.ne']
  change (1/B.a:ℝ)•uvVectorK (-I*(ω:ℂ)) k B (s/B.a) (rkBoundaryPair M (s/B.a))=canonicalRow (-I*(ω:ℂ)) k s (rkBoundaryPair M (s/B.a))
  unfold uvVectorK canonicalRow;rw [r]
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,Complex.real_smul] <;>push_cast <;>field_simp [ofReal_ne_zero.mpr a.ne'] <;>ring
theorem rkUVChart_contAt {k:ℝ} {ω:ℝ} {h:0<ω} (M:RKMatching k ω h) {s:ℝ} (p:0<s):
    ContinuousAt (rkUVChart M) s:=by
  have R:ContinuousAt (fun x:ℝ=>x/(narrowRealK k ω h).a) s:=(continuous_id.div_const _).continuousAt
  have C:ContinuousAt (rkBoundaryPair M) (s/(narrowRealK k ω h).a):=rkBoundary_cont M (div_pos p (band_a_pos (narrowRealK k ω h)))
  unfold rkUVChart
  exact C.comp' (f:=fun x:ℝ=>x/(narrowRealK k ω h).a) (x:=s) R
theorem rkMeet {k:ℝ} {ω:ℝ} {h:0<ω} (M:RKMatching k ω h):
    rkUVChart M (narrowRealK k ω h).a=rkHorChart k ω h (narrowRealK k ω h).a:=by
  unfold rkUVChart rkHorChart
  rw [div_self (band_a_pos (narrowRealK k ω h)).ne',sub_self,zero_div]
  exact M.matching
#print axioms matchRK_exists
end AdS5CFT4.Gauge.TensorMomentum
