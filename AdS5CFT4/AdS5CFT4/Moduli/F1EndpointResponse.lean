import AdS5CFT4.Moduli.F1EndpointResponseBound
import AdS5CFT4.Moduli.MultiCenterString
noncomputable section
namespace AdS5CFT4.Moduli.F1Endpoint
open Real Set Filter MeasureTheory Finset
open scoped Interval Topology BigOperators

def response(d:ℝ)(H:ℝ→ℝ)(q:ℝ):ℝ:=sInf (Set.range (energy d H q))
theorem actual_response_bracket{d q:ℝ}(dp:0<d)(hq:0≤q)(H:ℝ→ℝ)(HC:ContinuousOn H (Icc (0:ℝ) 1))
  (HP:∀t∈Icc (0:ℝ) 1,0≤H t):
  q*d*warpIntegral H-q^2*d^3*(warpIntegral H)^2≤response d H q ∧ response d H q≤q*d*warpIntegral H:=by
 have L:∀e∈Set.range (energy d H q),q*d*warpIntegral H-q^2*d^3*(warpIntegral H)^2≤e:=by
  rintro e ⟨Y,rfl⟩;exact actual_energy_lower dp hq H HC HP Y
 have B:BddBelow (Set.range (energy d H q)):=⟨_,L⟩
 have M:q*d*warpIntegral H∈Set.range (energy d H q):=⟨rigidShape,rigid_energy d H q⟩
 exact ⟨le_csInf ⟨_,M⟩ L,csInf_le B M⟩
theorem actual_response_limit{d:ℝ}(dp:0<d)(H:ℝ→ℝ)(HC:ContinuousOn H (Icc (0:ℝ) 1))
 (HP:∀t∈Icc (0:ℝ) 1,0≤H t):
 Tendsto (fun q:ℝ=>response d H q/q) (𝓝[>]0) (𝓝 (d*warpIntegral H)):=by
 have C:Continuous (fun q:ℝ=>d*warpIntegral H-q*d^3*(warpIntegral H)^2):=by fun_prop
 have Lo:Tendsto (fun q:ℝ=>d*warpIntegral H-q*d^3*(warpIntegral H)^2) (𝓝[>]0) (𝓝 (d*warpIntegral H)):=by
  simpa using C.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=0)
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Lo tendsto_const_nhds
 · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q hq
   have qp:0<q:=hq
   have J:=div_le_div_of_nonneg_right (actual_response_bracket dp qp.le H HC HP).1 qp.le
   have E:(q*d*warpIntegral H-q^2*d^3*(warpIntegral H)^2)/q=d*warpIntegral H-q*d^3*(warpIntegral H)^2:=by field_simp [qp.ne'] <;>ring
   rwa [E] at J
 · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q hq
   have qp:0<q:=hq
   have J:=div_le_div_of_nonneg_right (actual_response_bracket dp qp.le H HC HP).2 qp.le
   have E:(q*d*warpIntegral H)/q=d*warpIntegral H:=by field_simp [qp.ne'] <;>ring
   rwa [E] at J

def lineWarp{N:ℕ}(h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(a v:D3Transverse)(t:ℝ):ℝ:=
 multiWarp h P Q (a+t • v)
lemma line_warp_cont{N:ℕ}(h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(a v:D3Transverse)
 (reg:∀t∈Icc (0:ℝ) 1,a+t • v∉Set.range P):
 ContinuousOn (lineWarp h P Q a v) (Icc (0:ℝ) 1):=by
 unfold lineWarp multiWarp
 apply continuousOn_const.add
 change ContinuousOn (fun t:ℝ=>∑j:Fin N,Q j / ‖a+t • v-P j‖^4) (Icc (0:ℝ) 1)
 apply continuousOn_finsetSum
 intro j _
 have C:Continuous (fun t:ℝ=>‖a+t • v-P j‖^4):=by fun_prop
 exact continuousOn_const.div C.continuousOn (fun t ht=>pow_ne_zero 4 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun e=>reg t ht ⟨j,e.symm⟩))))
def physicalResponse{N:ℕ}(α h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(a v:D3Transverse)(q:ℝ):ℝ:=
 (stringTension α/2)*response ‖v‖ (lineWarp h P Q a v) q
theorem actual_D3_inertial_readout{N:ℕ}(Np:0<N){h:ℝ}(h0:0≤h)(α:ℝ)
 (P:Fin N→D3Transverse)(Q:Fin N→ℝ)(hQ:∀j,0<Q j)(a v:D3Transverse)(vn:v≠0)
 (reg:∀t∈Icc (0:ℝ) 1,a+t • v∉Set.range P):
 Tendsto (fun q:ℝ=>physicalResponse α h P Q a v q/q) (𝓝[>]0)
  (𝓝 ((stringTension α/2)*‖v‖*warpIntegral (lineWarp h P Q a v))):=by
 have C:=line_warp_cont h P Q a v reg
 have HP(t:ℝ)(ht:t∈Icc (0:ℝ) 1):0≤lineWarp h P Q a v t:=(multiWarp_positive Np h0 P Q hQ _ (reg t ht)).le
 have L:=(actual_response_limit (norm_pos_iff.mpr vn) _ C HP).const_mul (stringTension α/2)
 rw [←mul_assoc] at L
 apply L.congr
 intro q
 unfold physicalResponse
 ring
#print axioms actual_response_limit
#print axioms actual_D3_inertial_readout
end AdS5CFT4.Moduli.F1Endpoint
