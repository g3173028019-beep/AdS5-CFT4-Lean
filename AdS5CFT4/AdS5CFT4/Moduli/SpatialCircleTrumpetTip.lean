import AdS5CFT4.Moduli.SpatialCircleTrumpetCurvature
/-! The actual local dual of a smooth contractible circle develops
a singular geometry AND strong dual string coupling. The results
are computed on the original exact soliton radial function after
the local Buscher rule, not inferred from a leading schematic cone. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle.Trumpet
open Polyakov Real Filter Set
open scoped Topology

def scaledCurvature(L H ρ:ℝ):ℝ:=
  ρ^2*FDD L H (radius L H (ρ^2))-
  (FD L H (radius L H (ρ^2)))^2/(4*c L H^2*a L H (ρ^2))

theorem scaled_curvature_agrees {L H α ρ:ℝ}(lp:0<L)(hp:0<H)(ap:0<α)(rp:0<ρ):
    ρ^2*curvature L H α (radius L H (ρ^2))=scaledCurvature L H ρ:=by
  have cp:0<c L H:=by unfold c;positivity
  have hr:H<radius L H (ρ^2):=by unfold radius;linarith [mul_pos cp (sq_pos_of_pos rp)]
  rw [real_trumpet_curvature lp hp ap hr,show F L H (radius L H (ρ^2))=4*c L H^2*ρ^2*a L H (ρ^2) from exact_cigar_lapse lp hp (sq_nonneg ρ)]
  unfold scaledCurvature
  field_simp [cp.ne',rp.ne',(physical_a_pos lp hp (sq_nonneg ρ)).ne'] <;>ring

theorem cap_curvature_limit {L H α:ℝ}(lp:0<L)(hp:0<H)(ap:0<α):
    Tendsto (fun ρ:ℝ=>ρ^2*curvature L H α (radius L H (ρ^2))) (𝓝[>]0) (𝓝 (-4:ℝ)):=by
  have h:=physical_cigar_horizon lp hp
  have cp:0<c L H:=by unfold c;positivity
  have A:a L H 0=1:=h.2.1
  let R(x:ℝ):ℝ:=radius L H (x^2)
  have R0:R 0=H:=by simp [R,h.1]
  have rC:Continuous R:=by unfold R radius;fun_prop
  have fdC:ContinuousAt (FD L H) (R 0):=by
    rw [R0]
    exact (Black.lapse_second L H hp).continuousAt
  have fddC:ContinuousAt (FDD L H) (R 0):=by
    rw [R0]
    unfold FDD Black.lapseDD
    fun_prop (disch:=simp [hp.ne',lp.ne'])
  have ac:ContinuousAt (fun x:ℝ=>a L H (x^2)) 0:=by
    unfold a radius
    fun_prop (disch:=simp [hp.ne'])
  have nz:4*c L H^2*a L H ((0:ℝ)^2)≠0:=by
    rw [zero_pow (by decide:2≠0),A,mul_one];positivity
  have C:ContinuousAt (scaledCurvature L H) 0:=by
    unfold scaledCurvature
    exact ((continuous_id.pow 2).continuousAt.mul (fddC.comp rC.continuousAt)).sub
      (((fdC.comp rC.continuousAt).pow 2).div (ac.const_mul (4*c L H^2)) nz)
  have E:scaledCurvature L H 0= -4:=by
    unfold scaledCurvature
    simp only [zero_pow (by decide:2≠0),h.1,A,zero_mul,mul_one,zero_sub]
    change -((Black.lapseD L H H)^2/(4*c L H^2))=_
    rw [h.2.2]
    unfold κ
    field_simp [cp.ne'] <;>ring
  have T:Tendsto (scaledCurvature L H) (𝓝[>]0) (𝓝 (-4:ℝ)):=by
    rw [←E];exact C.continuousWithinAt.tendsto
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ρ rp
  exact (scaled_curvature_agrees lp hp ap (show 0<ρ from rp)).symm

theorem cap_dual_strong_coupling {L H gs α:ℝ}(lp:0<L)(hp:0<H)(gp:0<gs)(ap:0<α):
    Tendsto (fun ρ:ℝ=>dualCoupling L H gs α (radius L H (ρ^2))) (𝓝[>]0) atTop:=by
  have C:=cap_coupling_scaled_limit (gs:=gs) lp hp ap
  have P:0<gs*sqrt α/2:=by positivity
  have T:Tendsto (fun ρ:ℝ=>(gs*sqrt α/2)/ρ) (𝓝[>]0) atTop:=by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop P
  apply tendsto_atTop_mono' _ ?_ T
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),C.eventually
    (eventually_gt_nhds (show gs*sqrt α/2<gs*sqrt α by linarith))] with ρ rp h
  exact (div_le_iff₀ (show 0<ρ from rp)).mpr (by nlinarith [h])

#print axioms cap_curvature_limit
#print axioms cap_dual_strong_coupling
end AdS5CFT4.Moduli.SpatialCircle.Trumpet
