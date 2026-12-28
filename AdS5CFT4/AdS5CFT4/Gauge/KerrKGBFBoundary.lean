import AdS5CFT4.Gauge.KerrKGBFCharge
/-! Exact endpoint boundary work for regular horizon data and the
log-free AdS5 BF falloff φ~A/x. This explains the finite UV term in
the selected radial energy and why the bare mass-negative integral
alone is not the normalizable renormalized charge. It does not
assert integrability of arbitrary log-free solutions or particular
counterterm scheme beyond this exact finite boundary term. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrKGEnergy
open Real Filter Set
open AdS5CFT4.Moduli.EqualSpin
open scoped Topology

theorem lapse_over_x_atTop (u w:ℝ):
    Tendsto (fun x=>lapse u w x/x) atTop (𝓝 1):=by
  have V:Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have H:=((V.const_add 1).sub ((V.pow 2).const_mul (B u w))).add
    ((V.pow 3).const_mul (fiberC u w))
  have HH:Tendsto (fun x:ℝ=>1+x⁻¹-B u w*(x⁻¹)^2+fiberC u w*(x⁻¹)^3) atTop (𝓝 1):=by
    simpa using H
  apply HH.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold lapse B
  field_simp [hx.ne'] <;>ring

theorem actual_uv_work (u w:ℝ)(φ:ℝ→ℝ){A:ℝ}
    (uv:Tendsto (fun x=>x*φ x) atTop (𝓝 A)):
    Tendsto (work u w φ) atTop (𝓝 (A^2)):=by
  have H:= (lapse_over_x_atTop u w).mul (uv.pow 2)
  have H':Tendsto (fun x=>lapse u w x/x*(x*φ x)^2) atTop (𝓝 (A^2)):=by
    simpa using H
  apply H'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold work
  field_simp [hx.ne'] <;>ring

theorem actual_horizon_work {u w:ℝ}(up:0<u)(d:0<nonext u w)(φ:ℝ→ℝ){A:ℝ}
    (regular:Tendsto φ (𝓝[>] u) (𝓝 A)):
    Tendsto (work u w φ) (𝓝[>] u) (𝓝 0):=by
  have F:ContinuousAt (lapse u w) u:=(true_lapse_jet u w up).continuousAt
  have F':Tendsto (lapse u w) (𝓝[>] u) (𝓝 0):=by
    rw [←horizon_zero up d]
    exact F.continuousWithinAt
  have H:=((continuousWithinAt_id (s:=Ioi u) (x:=u)).tendsto.mul F').mul (regular.pow 2)
  change Tendsto (fun x=>x*lapse u w x*(φ x)^2) (𝓝[>] u) (𝓝 0)
  simpa using H

theorem physical_uv_energy_shift {L u w m a:ℝ}(φ:ℝ→ℝ)(p:ℝ→Covector){A B:ℝ}
    (uv:Tendsto (fun x=>x*φ x) atTop (𝓝 A))
    (bare:Tendsto (fun b=>charge L u w m a b φ p) atTop (𝓝 B)):
    Tendsto (fun b=>correctedCharge L u w m a b φ p) atTop
      (𝓝 (B+L^2*(A^2-work u w φ a))):=by
  exact bare.add (((actual_uv_work u w φ uv).sub_const (work u w φ a)).const_mul (L^2))
#print axioms lapse_over_x_atTop
#print axioms actual_uv_work
#print axioms actual_horizon_work
#print axioms physical_uv_energy_shift
end AdS5CFT4.Gauge.KerrKGEnergy
