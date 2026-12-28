import AdS5CFT4.SUSY.BaryonBPSProfile
import Mathlib.Analysis.Calculus.LHopital

/-! Real endpoint limits of the localized ν=0 D5 BPS solution.
The north pole closes at a finite nonzero radial position,
the south has the infinite-radius string spike and all normalized
electric displacement. No replacement by a smeared F1 distribution. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.SUSY.BaryonBPS

lemma eta_cont:Continuous eta:=by unfold eta;fun_prop
lemma Y_cont(C:ℝ):Continuous (Y C):=by
 unfold Y
 exact continuous_const.mul (eta_cont.rpow_const (by norm_num))
theorem endpoint_displacement:displacement 0=0 ∧ displacement π= -3*π/2:=by
 simp [displacement,eta];ring
theorem endpoint_charge:
 displacement π-displacement 0= -3*π/2:=by rw [endpoint_displacement.1,endpoint_displacement.2,sub_zero]
lemma eta_cubic_limit:Tendsto (fun x:ℝ=>eta x/x^3) (𝓝[>] 0) (𝓝 (2/3)):=by
 have H:Tendsto (fun x:ℝ=>sin x/x) (𝓝[>] 0) (𝓝 1):=
  tendsto_sin_div_nhdsNE_zero.mono_left (nhdsWithin_mono _ (by intro x hx;exact ne_of_gt hx))
 have D:Tendsto (fun x:ℝ=>2*sin x^2/(3*x^2)) (𝓝[>] 0) (𝓝 (2/3)):=by
  have Q: Tendsto (fun x:ℝ=>(2/3)*(sin x/x)^2) (𝓝[>] 0) (𝓝 (2/3)):=by
   simpa using (H.pow 2).const_mul (2/3:ℝ)
  apply Q.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp:0<x:=hx
  field_simp [hp.ne']
 apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun x:ℝ=>2*sin x^2) (g':=fun x:ℝ=>3*x^2)
 · exact Eventually.of_forall (eta_jet)
 · exact Eventually.of_forall (fun x=>by simpa using (hasDerivAt_pow 3 x))
 · filter_upwards [self_mem_nhdsWithin] with x hx
   have hp:0<x:=hx
   positivity
 · simpa [eta] using (eta_cont.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
 · simpa using ((continuous_pow 3).continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
 · exact D

theorem north_radius(C:ℝ):Tendsto (radius C) (𝓝[>] 0) (𝓝 (C*(2/3:ℝ)^(1/3:ℝ))):=by
 have H:Tendsto (fun x:ℝ=>sin x/x) (𝓝[>] 0) (𝓝 1):=
  tendsto_sin_div_nhdsNE_zero.mono_left (nhdsWithin_mono _ (by intro x hx;exact ne_of_gt hx))
 have Q:=((eta_cubic_limit.rpow_const (p:=1/3) (Or.inr (by norm_num))).const_mul C).div H one_ne_zero
 rw [div_one] at Q
 apply Q.congr'
 filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds (Iio_mem_nhds pi_pos))] with x hx hπ
 have hp:0<x:=hx
 have A:(x^3)^(1/3:ℝ)=x:=by rw [←rpow_natCast,←rpow_mul hp.le];norm_num
 change C*(eta x/x^3)^(1/3:ℝ)/(sin x/x)=radius C x
 rw [div_rpow (eta_pos hp).le (by positivity),A]
 unfold radius Y
 field_simp [hp.ne',(sinp hp hπ).ne']
 
theorem south_Y(C:ℝ):Tendsto (Y C) (𝓝[<] π) (𝓝 (C*π^(1/3:ℝ))):=by
 simpa [Y,eta] using ((Y_cont C).continuousAt (x:=π)).tendsto.mono_left nhdsWithin_le_nhds
theorem south_radius {C:ℝ}(Cp:0<C):Tendsto (radius C) (𝓝[<] π) atTop:=by
 have Yp:0<C*π^(1/3:ℝ):=mul_pos Cp (rpow_pos_of_pos pi_pos _)
 have H:Tendsto sin (𝓝[<] π) (𝓝 0):=by
  simpa using (continuous_sin.continuousAt (x:=π)).tendsto.mono_left nhdsWithin_le_nhds
 have G:Tendsto (fun x:ℝ=>sin x/Y C x) (𝓝[<] π) (𝓝[>] 0):=by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · change Tendsto (sin / Y C) (𝓝[<] π) (𝓝 0)
    simpa using H.div (south_Y C) Yp.ne'
  ·
   filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds (Ioi_mem_nhds pi_pos))] with x hπ hx
   exact div_pos (sinp hx hπ) (mul_pos Cp (rpow_pos_of_pos (eta_pos hx) _))
 have J:=tendsto_inv_nhdsGT_zero.comp G
 apply J.congr'
 exact Eventually.of_forall (fun x=>by simp [Function.comp_def,radius,inv_div])
#print axioms endpoint_charge
#print axioms north_radius
#print axioms south_radius
end AdS5CFT4.SUSY.BaryonBPS
