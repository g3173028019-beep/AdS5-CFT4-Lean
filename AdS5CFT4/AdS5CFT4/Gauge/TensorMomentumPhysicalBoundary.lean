import AdS5CFT4.Gauge.TensorMomentumEdgeSeam
import AdS5CFT4.Gauge.TensorMomentumSquareSeam
import AdS5CFT4.Gauge.TensorMomentumPhysicalHolomorphy
import AdS5CFT4.Gauge.TensorMomentumRealResponse
/-! Actual retarded finite-k response has its true real-frequency
boundary value, for every real k and positive ω INCLUDING the light
cone. The UV basis is analytic in q²+k² without any square-root
regularity assumption at q²+k²=0. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology ContDiff
def kEdgeMatchA (k:ℝ) (B:Band) (N:ℂ→X) (q:ℂ):ℂ:=
  uvDet (kEdgeHorSeam k B q) (uvPairSq (effSquare k q) B 0 (N q) 1)/4
def kEdgeMatchB (k:ℝ) (B:Band) (S:ℂ→X) (q:ℂ):ℂ:=
  uvDet (uvPairSq (effSquare k q) B 1 (S q) 1) (kEdgeHorSeam k B q)/4
theorem actual_kResponse_boundary (k:ℝ) {w:ℝ} (h:0<w):
    ∃M:RKMatching k w h,Tendsto (actualKResponse k) (𝓝[{q:ℂ|0<q.re}] (-I*(w:ℂ)))
      (𝓝 (betaC M.e+4*M.b/M.a)):=by
  let B:=narrowRealK k w h
  let z:ℂ:=-I*(w:ℂ)
  have hz:0≤z.re:=by unfold z;simp [Complex.mul_re]
  have nz:z≠0:=mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr h.ne')
  have p:‖kEdgeScatter k B z‖≤1/2:=kEdge_real_bound k h
  obtain ⟨σ,A,LA⟩:=uvSq_family B k 1 0 z
  obtain ⟨τ,D,LD⟩:=uvSq_family B k 0 1 z
  let S:ℂ→X:=fun q=>sol 4 σ (uvDataSq (effSquare k q) k B 1 0)
  let N:ℂ→X:=fun q=>sol 4 τ (uvDataSq (effSquare k q) k B 0 1)
  obtain ⟨e,eff⟩:=IsAlgClosed.exists_pow_nat_eq (effSquare k z) (n:=2) (by norm_num)
  have HS:Law 4 (uvDataK e k B 1 0) (S z):=by rw [←uvDataSq_eq eff];exact LA.self_of_nhds
  have HN:Law 4 (uvDataK e k B 0 1) (N z):=by rw [←uvDataSq_eq eff];exact LD.self_of_nhds
  let a:=kEdgeMatchA k B N
  let b:=kEdgeMatchB k B S
  have det:=uv_basis_detK HS HN eff
  have a0:a z=uvDet (rkHorPair k w h 0) (uvPairC e B 0 (N z) 1)/4:=by unfold a kEdgeMatchA;rw [kEdgeHor_real k h,uvPairSq_eq eff]
  have b0:b z=uvDet (uvPairC e B 1 (S z) 1) (rkHorPair k w h 0)/4:=by unfold b kEdgeMatchB;rw [kEdgeHor_real k h,uvPairSq_eq eff]
  let M:RKMatching k w h:=⟨e,eff,S z,N z,HS,HN,a z,b z,by rw [a0,b0];exact (cramer_uv _ _ _ det).symm⟩
  have n:a z≠0:=rkSource_ne M
  have H:=kEdgeHor_cont hz nz k B p
  have AS:ContinuousAt (fun q=>uvPairSq (effSquare k q) B 1 (S q) 1) z:=(seamSq_holo k B 1 A).continuousAt
  have DN:ContinuousAt (fun q=>uvPairSq (effSquare k q) B 0 (N q) 1) z:=(seamSq_holo k B 0 D).continuousAt
  have C1:ContinuousWithinAt a edgeSet z:=by
    unfold a kEdgeMatchA uvDet
    exact ((H.fst.mul DN.snd.continuousWithinAt).sub (H.snd.mul DN.fst.continuousWithinAt)).div_const 4
  have C2:ContinuousWithinAt b edgeSet z:=by
    unfold b kEdgeMatchB uvDet
    exact ((AS.fst.continuousWithinAt.mul H.snd).sub (AS.snd.continuousWithinAt.mul H.fst)).div_const 4
  have Q:ContinuousAt (effSquare k) z:=((continuous_id.pow 2).add continuous_const).continuousAt
  have C:ContinuousWithinAt (fun q=>betaSq (effSquare k q)+4*b q/a q) edgeSet z:=
    ((betaSq_holo _).continuousAt.comp Q).continuousWithinAt.add ((continuousWithinAt_const.mul C2).div C1 n)
  refine ⟨M,?_⟩
  have sub:{q:ℂ|0<q.re}⊆edgeSet:=by
    intro q h;change 0≤q.re;exact le_of_lt h
  have L:=C.mono sub
  have P:∀ᶠ q in 𝓝[{q:ℂ|0<q.re}] z,‖kEdgeScatter k B q‖≤3/4:=(kEdge_near_contraction hz nz k B p).filter_mono (nhdsWithin_mono _ sub)
  have T:=L.tendsto
  change Tendsto (fun q=>betaSq (effSquare k q)+4*b q/a q) _ (𝓝 (betaSq (effSquare k z)+4*b z/a z)) at T
  rw [betaSq_eq eff] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,P,LA.filter_mono nhdsWithin_le_nhds,LD.filter_mono nhdsWithin_le_nhds] with q pos bound U V
  let J:KFixedJost k q:=⟨pos,B,kEdgeMode k B q,fun t ht=>kEdgeMode_law k B pos.le (bound.trans_lt (by norm_num)) ht⟩
  have ef:effRoot k q^2=effSquare k q:=effRoot_sq k pos
  have US:Law 4 (uvDataK (effRoot k q) k B 1 0) (S q):=by rw [←uvDataSq_eq ef];exact U
  have UN:Law 4 (uvDataK (effRoot k q) k B 0 1) (N q):=by rw [←uvDataSq_eq ef];exact V
  let F:=makeKFixedMatch J (effRoot_sq k pos) US UN
  have v:kEdgeHorSeam k B q=kFixedHorPair J 0:=by
    rw [kEdgeHor_open pos];exact kSeam_horizon_actual J (kEdgeMode_open pos k B)
  have aF:F.a=a q:=by unfold F makeKFixedMatch a kEdgeMatchA;rw [v,uvPairSq_eq ef]
  have bF:F.b=b q:=by unfold F makeKFixedMatch b kEdgeMatchB;rw [v,uvPairSq_eq ef]
  unfold actualKResponse;rw [dif_pos pos,←aF,←bF,betaSq_eq ef]
  exact kFinite_chart_independent F (matchK k q pos)
#print axioms actual_kResponse_boundary
end AdS5CFT4.Gauge.TensorMomentum
