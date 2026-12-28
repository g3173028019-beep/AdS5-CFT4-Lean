import AdS5CFT4.Protected.S5FinitePoissonLimit

/-! Angular resolution in the genuine primitive protected operator norm.
The missing J=0,1 projectors survive as finite subtraction terms but
are negligible in a normalized point packet in the sharply localized
large-rank Abel limit. The diagonal divergence has the fifth power of
angular resolution. This is a selected protected-sector statement. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Packet.Poisson
open Real Complex Filter RoundFive TenGreen.Zonal
open scoped Topology

theorem geometric_diagonal_scaling(s:S):Tendsto (fun r:ℝ=>((1-r)^5:ℂ)*primitiveKernel r s s) (𝓝[<]1)
 (𝓝 (2/(Real.pi:ℂ)^3)):=by
 let f:=fun r:ℝ=>((1+r:ℝ):ℂ)/(Real.pi:ℂ)^3-((1-r)^5:ℂ)*(projector s s 0+(r:ℂ)*projector s s 1)
 have H:Continuous f:=by
  let R:ℝ→ℂ:=fun r=>r
  have cR:Continuous R:=Complex.continuous_ofReal
  exact ((continuous_const.add cR).div_const _).sub (((continuous_const.sub cR).pow 5).mul (continuous_const.add (cR.mul continuous_const)))
 have Z:f 1=2/(Real.pi:ℂ)^3:=by unfold f;norm_num only [Complex.ofReal_one,show (1:ℂ)+1=2 by norm_num,sub_self,zero_pow (by decide:5≠0),zero_mul,sub_zero]
 rw [←Z];apply (H.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with r hr
 change r<1 at hr
 unfold primitiveKernel f;rw [diagonal_exact hr]
 push_cast
 have N:(1-(r:ℂ))≠0:=by exact_mod_cast (show 1-r≠0 by linarith)
 field_simp [N];ring

theorem primitive_offdiag_limit(s t:S)(h:cosValue s t<1):
 Tendsto (fun r:ℝ=>primitiveKernel r s t) (𝓝[<]1)
  (𝓝 (-projector s t 0-projector s t 1)):=by
 have H: Tendsto (fun r:ℝ=>kernel r s t) (𝓝[<]1) (𝓝 0):=by
  unfold kernel;exact angular_offdiag h
 have T:=Complex.continuous_ofReal.continuousAt.tendsto.comp H
 have U:Tendsto (fun r:ℝ=>(r:ℂ)*projector s t 1) (𝓝[<]1) (𝓝 (projector s t 1)):=by
  have V:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[<]1) (𝓝 (1:ℂ)):=by exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [one_mul] using V.mul_const (projector s t 1)
 unfold primitiveKernel
 have Q:=(T.sub_const (projector s t 0)).sub U
 simpa only [Complex.ofReal_zero,zero_sub,Function.comp_apply] using Q

/-- Exact limiting normalized overlap of distinct angular directions.
For the stated separated directions the unnormalized primitive kernel
has the low-charge subtraction; the overlap vanishes after the actual
positive fifth-power diagonal normalization. -/
theorem normalized_angular_locality(s t:S)(h:cosValue s t<1):
 Tendsto (fun r:ℝ=>primitiveKernel r s t/primitiveKernel r s s) (𝓝[<]1) (𝓝 0):=by
 have H:Tendsto (fun r:ℝ=>((1-r)^5:ℂ)) (𝓝[<]1) (𝓝 0):=by
  have C:Continuous (fun r:ℝ=>((1-r)^5:ℂ)):=(continuous_const.sub Complex.continuous_ofReal).pow 5
  simpa only [Complex.ofReal_one,sub_self,zero_pow (by decide:5≠0)] using C.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Set.Iio 1))
 have A:=H.mul (primitive_offdiag_limit s t h)
 have B:=geometric_diagonal_scaling s
 have P:(2/(Real.pi:ℂ)^3)≠0:=div_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero))
 have Q:=A.div B P
 have E:(fun r:ℝ=>((1-r)^5:ℂ)*primitiveKernel r s t/(((1-r)^5:ℂ)*primitiveKernel r s s))=ᶠ[𝓝[<]1]
  fun r=>primitiveKernel r s t/primitiveKernel r s s:=by
  filter_upwards [self_mem_nhdsWithin] with r hr
  change r<1 at hr
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast (show 1-r≠0 by linarith)))]
 simpa only [zero_mul,zero_div] using Q.congr' E

#print axioms geometric_diagonal_scaling
#print axioms normalized_angular_locality
end AdS5CFT4.Protected.S5Packet.Poisson
