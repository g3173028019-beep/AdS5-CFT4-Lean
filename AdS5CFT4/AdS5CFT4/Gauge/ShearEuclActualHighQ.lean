import AdS5CFT4.Gauge.ShearEuclOpticalTips
import AdS5CFT4.Gauge.ShearSpectralFiniteRelative
import AdS5CFT4.Gauge.ShearSpectralAction
/-! Actual Euclidean solutions obey the finite-relative-action and work
conditions. The prior high-Q variational bound now applies to a
constructed normalized solution; equal geometric-cutoff subtraction is
verified independently. No causal dispersion relation is assumed here. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Real Set Filter MeasureTheory
open scoped Topology
theorem remainder_uv {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (remainderE M) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  unfold remainderE;simpa only [sub_self] using (field_uv M).sub UV_vacuum.1
theorem remainder_uv2 {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (fun x=>remainderE M x/x^2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have A:=(field_uv2 M).add scale_slope;norm_num at A
  apply A.congr';filter_upwards with x
  unfold remainderE logSlope;ring
theorem vacuum_ir: Tendsto U atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 0) ∧ Tendsto vacuumFlux atTop (𝓝 0):=by
  have A:Tendsto U atTop (𝓝 0):=by unfold U;simpa using (IR_K 2 2).div_const 2
  have B:Tendsto V atTop (𝓝 0):=by unfold V;simpa using ((IR_K 2 1).div_const 2).neg
  have t:Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have W:Tendsto w0 atTop (𝓝 0):=by
    have C:=t.pow 3;norm_num at C
    apply C.congr;intro x;unfold w0;rw [one_div]
  refine ⟨A,B,?_⟩
  unfold vacuumFlux;simpa only [mul_zero] using W.mul B
theorem current_ir {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (thermalFlux Q (remainderE M)) atTop (𝓝 0):=by
  apply (actual_ir M).2.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x p
  exact (thermal_current M p).symm
theorem relative_uv2 {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (fun x=>x^2*relativeFlux Q (remainderE M) x) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have E:=((current_uv2 M).sub vacuum_flux_scale).const_mul (Q^4);norm_num at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with x p
  unfold relativeFlux;rw [thermal_current M p];ring
theorem C_actual_uv {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (C Q (remainderE M)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have A:=((relative_uv2 M).mul (remainder_uv2 M)).const_mul 2;norm_num at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with x (p:0<x)
  unfold C relativeFlux;rw [if_neg (not_le.mpr p)]
  field_simp [p.ne'] <;>ring
theorem relative_ir {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (relativeFlux Q (remainderE M)) atTop (𝓝 0):=by
  unfold relativeFlux;simpa only [sub_self,mul_zero] using ((current_ir M).sub vacuum_ir.2.2).const_mul (Q^4)
theorem remainder_ir {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):Tendsto (remainderE M) atTop (𝓝 0):=by
  unfold remainderE;simpa only [sub_self] using (actual_ir M).1.sub vacuum_ir.1
theorem C_actual_ir {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (C Q (remainderE M)) atTop (𝓝 0):=by
  have A:=((relative_ir M).mul (remainder_ir M)).const_mul 2;norm_num at A
  apply A.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x (p:0<x)
  unfold C relativeFlux;rw [if_neg (not_le.mpr p)];ring
theorem actual_radialWork_ir {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (radialWork Q (remainderE M)) atTop (𝓝 0):=by
  have F:=((actual_ir M).1.mul (relative_ir M)).sub ((vacuum_ir.2.2.const_mul (Q^4)).mul (remainder_ir M))
  simp only [mul_zero,sub_self] at F
  apply F.congr'
  filter_upwards with x
  unfold radialWork remainderE;ring
theorem actual_regular {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):Regular Q (remainderE M):=
  regular_from_endwork h (fun x hx=>(remainderE_d M hx).differentiableAt.differentiableWithinAt)
    (fun x hx=>actual_stationary M hx) (remainder_uv M) (C_actual_uv M) (C_actual_ir M)
def trueRemainder (Q:ℝ):ℝ→ℝ:=if p:0<Q then remainderE (matchingE Q p) else 0
theorem true_regular {Q:ℝ} (h:0<Q):Regular Q (trueRemainder Q):=by unfold trueRemainder;rw [dif_pos h];exact actual_regular _
theorem true_uv2 {Q:ℝ} (h:0<Q):Tendsto (fun x=>trueRemainder Q x/x^2) (𝓝[>] 0) (𝓝 0):=by
  unfold trueRemainder;rw [dif_pos h];exact remainder_uv2 _
theorem true_work_ir {Q:ℝ} (h:0<Q):Tendsto (radialWork Q (trueRemainder Q)) atTop (𝓝 0):=by
  unfold trueRemainder;rw [dif_pos h];exact actual_radialWork_ir _
theorem actual_relative_energy_high_Q:
    Tendsto (fun Q=>∫x in Ioi (0:ℝ),action Q (trueRemainder Q) x) atTop (𝓝 (6/5)):=
  actual_mode_high_frequency ((eventually_gt_atTop (0:ℝ)).mono fun _ h=>true_regular h)
theorem actual_canonical_high_Q:
    Tendsto (fun Q=> -limUnder (𝓝[>] (0:ℝ)) (relativeFlux Q (trueRemainder Q))) atTop (𝓝 (6/5)):=
  renormalized_uv_flux ((eventually_gt_atTop (0:ℝ)).mono fun _ h=>true_regular h)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ h=>true_work_ir h)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ h=>true_uv2 h)
def equalCutoff (Q:ℝ) (x:ℝ):ℝ:=Q^4*(thermalFlux Q (trueRemainder Q) x-vacuumFlux (y Q x))
theorem equal_cutoff_limit {Q:ℝ} (h:0<Q):
    Tendsto (equalCutoff Q) (𝓝[>] (0:ℝ)) (𝓝 (-(∫x in Ioi (0:ℝ),action Q (trueRemainder Q) x))):=by
  have C:=canonical_limit (true_regular h) (true_work_ir h) (true_uv2 h)
  have D:=((cutoff_equiv h).const_mul (Q^4));norm_num at D
  have T:=C.add D;simp only [add_zero] at T
  apply T.congr';filter_upwards with x;unfold equalCutoff relativeFlux;ring
theorem actual_same_cutoff_high_Q:
    Tendsto (fun Q=> -limUnder (𝓝[>] (0:ℝ)) (equalCutoff Q)) atTop (𝓝 (6/5)):=by
  apply actual_relative_energy_high_Q.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with Q h
  rw [(equal_cutoff_limit h).limUnder_eq,neg_neg]
#print axioms actual_regular
#print axioms actual_canonical_high_Q
#print axioms actual_same_cutoff_high_Q
end AdS5CFT4.Gauge.ShearSpectral.Euclidean

