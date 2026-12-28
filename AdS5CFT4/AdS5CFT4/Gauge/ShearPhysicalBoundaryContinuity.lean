import AdS5CFT4.Gauge.ShearBoundarySeamContinuity
import AdS5CFT4.Gauge.ShearBoundaryUVIdentity
import AdS5CFT4.Gauge.ShearComplexPhysicalHolomorphy
/-! Identification of the actual holomorphic upper-half-plane
response with an actual real-frequency physical scattering solution.
The fixed band at the limiting real frequency is shared with the
oscillatory branch. The UV family is the original continuous
regular-singular data, and cross-chart Dirichlet uniqueness identifies
the nearby response with the adaptive physical branch. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter RealFrequency
open AdS5CFT4.Gauge.BulkSound (S extn)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology ContDiff
def edgeMatchA (B:Band) (N:ℂ→X) (q:ℂ):ℂ:=uvDet (edgeHorSeam B q) (uvPairC q B 0 (N q) 1)/4
def edgeMatchB (B:Band) (S:ℂ→X) (q:ℂ):ℂ:=uvDet (uvPairC q B 1 (S q) 1) (edgeHorSeam B q)/4
theorem actual_response_boundary {w:ℝ} (h:0<w):
    ∃M:Scattering w h,Tendsto actualResponse (𝓝[{q:ℂ|0<q.re}] (-I*(w:ℂ)))
      (𝓝 (betaC (-I*(w:ℂ))+4*M.b/M.a)):=by
  let B:=narrow w h
  let z:ℂ:=-I*(w:ℂ)
  have hz:0≤z.re:=by unfold z;simp [Complex.mul_re]
  have nz:z≠0:=mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr h.ne')
  have p:‖edgeScatter B z‖≤1/2:=edge_real_bound h
  obtain ⟨σ,A,LA⟩:=uv_holomorphic_family B 1 0 z
  obtain ⟨τ,D,LD⟩:=uv_holomorphic_family B 0 1 z
  let S:ℂ→X:=fun q=>sol 4 σ (uvDataC q B 1 0)
  let N:ℂ→X:=fun q=>sol 4 τ (uvDataC q B 0 1)
  have HS:Law 4 (uvData w B 1 0) (S z):=by rw [←boundary_uvData];exact LA.self_of_nhds
  have HN:Law 4 (uvData w B 0 1) (N z):=by rw [←boundary_uvData];exact LD.self_of_nhds
  let a:=edgeMatchA B N
  let b:=edgeMatchB B S
  have det:=uv_basis_det HS HN
  have a0:a z=uvDet (horPair w h 0) (uvPair w B 0 (N z) 1)/4:=by unfold a edgeMatchA;rw [edgeHor_real h,boundary_uvPair]
  have b0:b z=uvDet (uvPair w B 1 (S z) 1) (horPair w h 0)/4:=by unfold b edgeMatchB;rw [edgeHor_real h,boundary_uvPair]
  let M:Scattering w h:=⟨S z,N z,HS,HN,a z,b z,by rw [a0,b0];exact (cramer_uv _ _ _ det).symm⟩
  have n:a z≠0:=scattering_source_ne M
  have H:=edgeHorSeam_cont hz nz B p
  have AS:ContinuousAt (fun q=>uvPairC q B 1 (S q) 1) z:=(seam_uv_holo B 1 A).continuousAt
  have DN:ContinuousAt (fun q=>uvPairC q B 0 (N q) 1) z:=(seam_uv_holo B 0 D).continuousAt
  have C1:ContinuousWithinAt a edgeSet z:=by
    unfold a edgeMatchA uvDet
    exact ((H.fst.mul DN.snd.continuousWithinAt).sub (H.snd.mul DN.fst.continuousWithinAt)).div_const 4
  have C2:ContinuousWithinAt b edgeSet z:=by
    unfold b edgeMatchB uvDet
    exact ((AS.fst.continuousWithinAt.mul H.snd).sub (AS.snd.continuousWithinAt.mul H.fst)).div_const 4
  have C:ContinuousWithinAt (fun q=>betaC q+4*b q/a q) edgeSet z:=
    (beta_holo z).continuousAt.continuousWithinAt.add ((continuousWithinAt_const.mul C2).div C1 n)
  refine ⟨M,?_⟩
  have sub:{q:ℂ|0<q.re}⊆edgeSet:=by
    intro q h;change 0≤q.re;exact le_of_lt h
  have L:=C.mono sub
  have P:∀ᶠ q in 𝓝[{q:ℂ|0<q.re}] z,‖edgeScatter B q‖≤3/4:=(edge_near_contraction hz nz B p).filter_mono (nhdsWithin_mono _ sub)
  apply L.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin,P,LA.filter_mono nhdsWithin_le_nhds,LD.filter_mono nhdsWithin_le_nhds] with q pos bound U V
  let J:FixedJost q:=⟨pos,B,edgeMode B q,fun t ht=>edgeMode_law B pos.le (bound.trans_lt (by norm_num)) ht⟩
  let F:=makeFixedMatch J U V
  have e:edgeHorSeam B q=fixedHorPair J 0:=by
    rw [edgeHor_open pos]
    exact seam_horizon_actual J (edgeMode_open pos B)
  have aF:F.a=a q:=by unfold F makeFixedMatch a edgeMatchA;rw [e]
  have bF:F.b=b q:=by unfold F makeFixedMatch b edgeMatchB;rw [e]
  unfold actualResponse;rw [dif_pos pos,←aF,←bF]
  exact finite_response_chart_independent F (matchingC q pos)
#print axioms actual_response_boundary
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

