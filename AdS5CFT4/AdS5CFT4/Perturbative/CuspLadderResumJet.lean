import AdS5CFT4.Perturbative.CuspLadderResum

/-! Actual summed ladder PDE. Extend the continuous packet
from an arbitrary larger finite rectangle by clamping
both coordinates. This permits use of genuine mixed FTC,
without exchanging an infinite sum of unbounded
derivatives or postulating a smooth solution of Eq.(42). -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real MeasureTheory Set intervalIntegral Filter
open scoped Topology

def clamp(R x:ℝ):ℝ:=min R (max 0 x)
def extension(P:ℝ×ℝ→ℝ)(R:ℝ)(z:ℝ×ℝ):ℝ:=
  total P (clamp R z.1,clamp R z.2)

theorem clamp_mem(R x:ℝ)(h:0≤R):clamp R x∈Icc 0 R:=by
  unfold clamp
  exact ⟨le_min h (le_max_left _ _),min_le_left _ _⟩

theorem clamp_eq {R x:ℝ}(h:x∈Icc 0 R):clamp R x=x:=by
  unfold clamp;rw [max_eq_right h.1,min_eq_right h.2]

theorem extension_eq(P:ℝ×ℝ→ℝ)(R:ℝ)(z:ℝ×ℝ)
    (H:z∈Icc 0 R×ˢ Icc 0 R):extension P R z=total P z:=by
  unfold extension;rw [clamp_eq H.1,clamp_eq H.2]
  rfl

theorem extension_cont {P:ℝ×ℝ→ℝ}(A:Continuous P){M R:ℝ}
    (m:0≤M)(H:∀z,0≤P z ∧ P z≤M)(r:0≤R):
    Continuous (extension P R):=by
  have C:Continuous (clamp R):=(continuous_max continuous_const continuous_id).min continuous_const |>.congr
      (fun x=>min_comm _ _)
  exact (total_continuousOn A m H r r).comp_continuous
    ((C.comp continuous_fst).prodMk (C.comp continuous_snd))
    (fun z=>⟨clamp_mem R z.1 r,clamp_mem R z.2 r⟩)

theorem actual_ext_volterra {P:ℝ×ℝ→ℝ}(A:Continuous P){M R T S:ℝ}
    (m:0≤M)(H:∀z,0≤P z ∧ P z≤M)(t:T∈Icc 0 R)(s:S∈Icc 0 R):
    total P (T,S)=1+step P (extension P R) (T,S):=by
  rw [actual_volterra A m H t.1 s.1]
  congr 1
  unfold step
  apply intervalIntegral.integral_congr
  intro u U
  rw [uIcc_of_le t.1] at U
  apply intervalIntegral.integral_congr
  intro v V
  rw [uIcc_of_le s.1] at V
  rw [extension_eq P R (u,v) ⟨⟨U.1,U.2.trans t.2⟩,⟨V.1,V.2.trans s.2⟩⟩]

theorem actual_first_inside {P:ℝ×ℝ→ℝ}(A:Continuous P){M R T S:ℝ}
    (m:0≤M)(H:∀z,0≤P z ∧ P z≤M)(h:0≤R)
    (t:T∈Ioo 0 R)(s:S∈Icc 0 R):
    deriv (fun u=>total P (u,S)) T=deriv (fun u=>step P (extension P R) (u,S)) T:=by
  have E:(fun u=>total P (u,S)) =ᶠ[𝓝 T] (fun u=>1+step P (extension P R) (u,S)):=by
    filter_upwards [Ioo_mem_nhds t.1 t.2] with u U
    exact actual_ext_volterra A m H ⟨U.1.le,U.2.le⟩ s
  rw [E.deriv_eq]
  have J:=rung_first_jet A (extension_cont A m H h) T S
  rw [(J.const_add 1).deriv,J.deriv]

theorem actual_summed_mixed_PDE {P:ℝ×ℝ→ℝ}(A:Continuous P){M T S:ℝ}
    (m:0≤M)(H:∀z,0≤P z ∧ P z≤M)(t:0<T)(s:0<S):
    HasDerivAt (fun v=>deriv (fun u=>total P (u,v)) T) (P (T,S)*total P (T,S)) S:=by
  let R:=max T S+1
  have tR:T<R:=by unfold R;linarith [le_max_left T S]
  have sR:S<R:=by unfold R;linarith [le_max_right T S]
  have h:0≤R:=t.le.trans tR.le
  have J:=rung_mixed_jet A (extension_cont A m H h) T S
  rw [extension_eq P R (T,S) ⟨⟨t.le,tR.le⟩,⟨s.le,sR.le⟩⟩] at J
  apply J.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds s sR] with v V
  exact actual_first_inside A m H h ⟨t,tR⟩ ⟨V.1.le,V.2.le⟩

#print axioms actual_summed_mixed_PDE
end AdS5CFT4.Perturbative.CuspLadder
