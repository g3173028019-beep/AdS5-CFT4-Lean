import AdS5CFT4.Gauge.TensorZeroResponse
/-! Actual q→0 retarded limit at arbitrary fixed real spatial k equals
the genuine regular static bulk response. The proof uses the true
log-dominated horizon operator and polynomial UV seam across q=0,
not a formal interchange of limits. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.BulkSound (S extn)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology ContDiff
def awareMatchA (k:ℝ) (B:Band) (N:ℂ→X) (q:ℂ):ℂ:=
  uvDet (awareHorSeam k B q) (uvPairSq (effSquare k q) B 0 (N q) 1)/4
def awareMatchB (k:ℝ) (B:Band) (S:ℂ→X) (q:ℂ):ℂ:=
  uvDet (uvPairSq (effSquare k q) B 1 (S q) 1) (awareHorSeam k B q)/4
theorem actual_zero_dynamic_match (k:ℝ):
    ∃M:ZeroMatch k (zeroBand k),Tendsto (actualKResponse k) (𝓝[{q:ℂ|0<q.re}] (0:ℂ))
      (𝓝 (betaC (k:ℂ)+4*M.b/M.a)):=by
  let B:=zeroBand k
  let z:ℂ:=0
  have p:‖zeroTensorOp k B‖≤1/2:=zeroTensor_contract k
  have p0:‖zeroTensorOp k B‖<1:=p.trans_lt (by norm_num)
  obtain ⟨σ,A,LA⟩:=uvSq_family B k 1 0 z
  obtain ⟨τ,D,LD⟩:=uvSq_family B k 0 1 z
  let S:ℂ→X:=fun q=>sol 4 σ (uvDataSq (effSquare k q) k B 1 0)
  let N:ℂ→X:=fun q=>sol 4 τ (uvDataSq (effSquare k q) k B 0 1)
  have eff:(k:ℂ)^2=effSquare k z:=by unfold effSquare z;simp
  have HS:Law 4 (uvDataK (k:ℂ) k B 1 0) (S z):=by rw [←uvDataSq_eq eff];exact LA.self_of_nhds
  have HN:Law 4 (uvDataK (k:ℂ) k B 0 1) (N z):=by rw [←uvDataSq_eq eff];exact LD.self_of_nhds
  let a:=awareMatchA k B N
  let b:=awareMatchB k B S
  have det:=uv_basis_detK HS HN (q:=(0:ℂ)) (by simp)
  have a0:a z=uvDet (zeroHorPair k B 0) (uvPairC (k:ℂ) B 0 (N z) 1)/4:=by unfold a awareMatchA;rw [show z=0 from rfl,awareHor_zero,uvPairSq_eq eff]
  have b0:b z=uvDet (uvPairC (k:ℂ) B 1 (S z) 1) (zeroHorPair k B 0)/4:=by unfold b awareMatchB;rw [show z=0 from rfl,awareHor_zero,uvPairSq_eq eff]
  let M:ZeroMatch k B:=⟨p0,S z,N z,HS,HN,a z,b z,by rw [a0,b0];exact (cramer_uv _ _ _ det).symm⟩
  have n:a z≠0:=zeroSource_ne M
  have H:=awareHor_cont k B p
  have AS:ContinuousAt (fun q=>uvPairSq (effSquare k q) B 1 (S q) 1) z:=(seamSq_holo k B 1 A).continuousAt
  have DN:ContinuousAt (fun q=>uvPairSq (effSquare k q) B 0 (N q) 1) z:=(seamSq_holo k B 0 D).continuousAt
  have C1:ContinuousWithinAt a edgeSet z:=by
    unfold a awareMatchA uvDet
    exact ((H.fst.mul DN.snd.continuousWithinAt).sub (H.snd.mul DN.fst.continuousWithinAt)).div_const 4
  have C2:ContinuousWithinAt b edgeSet z:=by
    unfold b awareMatchB uvDet
    exact ((AS.fst.continuousWithinAt.mul H.snd).sub (AS.snd.continuousWithinAt.mul H.fst)).div_const 4
  have Q:ContinuousAt (effSquare k) z:=((continuous_id.pow 2).add continuous_const).continuousAt
  have C:ContinuousWithinAt (fun q=>betaSq (effSquare k q)+4*b q/a q) edgeSet z:=
    ((betaSq_holo _).continuousAt.comp Q).continuousWithinAt.add ((continuousWithinAt_const.mul C2).div C1 n)
  refine ⟨M,?_⟩
  have sub:{q:ℂ|0<q.re}⊆edgeSet:=by intro q h;change 0≤q.re;exact le_of_lt h
  have L:=C.mono sub
  have P:∀ᶠ q in 𝓝[{q:ℂ|0<q.re}] z,‖zeroAwareScatter k B q‖≤3/4:=(aware_near k B p).filter_mono (nhdsWithin_mono _ sub)
  have T:=L.tendsto
  change Tendsto (fun q=>betaSq (effSquare k q)+4*b q/a q) _ (𝓝 (betaSq (effSquare k z)+4*b z/a z)) at T
  rw [betaSq_eq eff] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,P,LA.filter_mono nhdsWithin_le_nhds,LD.filter_mono nhdsWithin_le_nhds] with q pos bound U V
  rw [aware_nonzero k B (q_ne pos),kEdge_open pos] at bound
  let J:KFixedJost k q:=⟨pos,B,fixedTensorMode k B q,fun t ht=>fixed_kMode_law pos k B (bound.trans_lt (by norm_num)) ht⟩
  have ef:effRoot k q^2=effSquare k q:=effRoot_sq k pos
  have US:Law 4 (uvDataK (effRoot k q) k B 1 0) (S q):=by rw [←uvDataSq_eq ef];exact U
  have UN:Law 4 (uvDataK (effRoot k q) k B 0 1) (N q):=by rw [←uvDataSq_eq ef];exact V
  let F:=makeKFixedMatch J (effRoot_sq k pos) US UN
  have v:awareHorSeam k B q=kFixedHorPair J 0:=by rw [awareHor_open k B pos];exact kSeam_horizon_actual J rfl
  have aF:F.a=a q:=by unfold F makeKFixedMatch a awareMatchA;rw [v,uvPairSq_eq ef]
  have bF:F.b=b q:=by unfold F makeKFixedMatch b awareMatchB;rw [v,uvPairSq_eq ef]
  unfold actualKResponse;rw [dif_pos pos,←aF,←bF,betaSq_eq ef]
  exact kFinite_chart_independent F (matchK k q pos)
#print axioms actual_zero_dynamic_match
end AdS5CFT4.Gauge.TensorMomentum.Static
