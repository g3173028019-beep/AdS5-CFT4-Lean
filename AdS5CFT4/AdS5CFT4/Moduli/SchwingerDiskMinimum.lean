import AdS5CFT4.Moduli.SchwingerDiskGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! The Euclidean cap is the global minimum among regular positive
polar graphs with constant finite boundary z(R,θ)=z₀. Angular terms
can only increase the area; no assumption of rotational symmetry in
the competitor. This is not an assertion about arbitrary worldsheet
topologies. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerDisk
open Real Set Filter MeasureTheory
open scoped Topology Interval
theorem calD_cont {R:ℝ}{Z P:ℝ→ℝ}(zc:ContinuousOn Z (Icc 0 R))(pc:ContinuousOn P (Icc 0 R))
    (zp:∀r∈Icc 0 R,0<Z r):
    ContinuousOn (fun r=>calD r (Z r) (P r)) (Icc 0 R):=by
  have sc:ContinuousOn (fun r=>sqrt (r^2+Z r^2)) (Icc 0 R):=
    ((continuous_id.pow 2).continuousOn.add (zc.pow 2)).sqrt
  have d1:ContinuousOn (fun r=>r/(Z r*sqrt (r^2+Z r^2))) (Icc 0 R):=
    continuous_id.continuousOn.div (zc.mul sc) (fun r h=>mul_ne_zero (zp r h).ne'
      (sqrt_pos.mpr (by positivity [zp r h])).ne')
  have d2:ContinuousOn (fun r=>r^2*P r/(Z r^2*sqrt (r^2+Z r^2))) (Icc 0 R):=
    ((continuous_id.pow 2).continuousOn.mul pc).div ((zc.pow 2).mul sc)
      (fun r h=>mul_ne_zero (pow_ne_zero 2 (zp r h).ne') (sqrt_pos.mpr (by positivity [zp r h])).ne')
  exact d1.sub d2
theorem density_cont {R L:ℝ}{Z P Q:ℝ→ℝ}
    (zc:ContinuousOn Z (Icc 0 R))(pc:ContinuousOn P (Icc 0 R))(qc:ContinuousOn Q (Icc 0 R))
    (zp:∀r∈Icc 0 R,0<Z r):
    ContinuousOn (fun r=>density L r (Z r) (P r) (Q r)) (Icc 0 R):=by
  unfold density
  have a:ContinuousOn (fun r=>L^2/(Z r)^2) (Icc 0 R):=
    continuousOn_const.div (zc.pow 2) (fun r h=>by change Z r ^ 2 ≠ 0;exact pow_ne_zero 2 (zp r h).ne')
  have b:ContinuousOn (fun r=>sqrt (r^2*(1+P r^2)+Q r^2)) (Icc 0 R):=
    (((continuous_id.pow 2).continuousOn.mul (continuousOn_const.add (pc.pow 2))).add (qc.pow 2)).sqrt
  exact a.mul b
theorem true_cal_integral {R:ℝ}{Z P:ℝ→ℝ}(rp:0≤R)
    (zc:ContinuousOn Z (Icc 0 R))(pc:ContinuousOn P (Icc 0 R))
    (zp:∀r∈Icc 0 R,0<Z r)
    (d:∀r∈Ioo 0 R,HasDerivAt Z (P r) r):
    (∫r in (0:ℝ)..R,calD r (Z r) (P r))=calibration R (Z R)-1:=by
  have c:ContinuousOn (fun r=>calibration r (Z r)) (Icc 0 R):=by
    unfold calibration
    exact (((continuous_id.pow 2).continuousOn.add (zc.pow 2)).sqrt).div zc (fun r h=>(zp r h).ne')
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le rp c
    (fun r hr=>actual_cal_jet (zp r ⟨hr.1.le,hr.2.le⟩) (d r hr))
    ((calD_cont zc pc zp).intervalIntegrable_of_Icc rp)
  rw [calibration_zero (zp 0 ⟨le_rfl,rp⟩)] at e
  exact e
theorem arbitrary_radial_graph {R L z0:ℝ}{Z P Q:ℝ→ℝ}(rp:0≤R)
    (zc:ContinuousOn Z (Icc 0 R))(pc:ContinuousOn P (Icc 0 R))(qc:ContinuousOn Q (Icc 0 R))
    (zp:∀r∈Icc 0 R,0<Z r)(endpt:Z R=z0)
    (d:∀r∈Ioo 0 R,HasDerivAt Z (P r) r):
    L^2*(calibration R z0-1)≤∫r in (0:ℝ)..R,density L r (Z r) (P r) (Q r):=by
  rw [←endpt,←true_cal_integral rp zc pc zp d,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on rp
  · exact ((calD_cont zc pc zp).const_mul _).intervalIntegrable_of_Icc rp
  · exact (density_cont zc pc qc zp).intervalIntegrable_of_Icc rp
  · intro r hr
    exact actual_pointwise_calibration hr.1 (zp r hr)
def capArea(L R z0:ℝ):ℝ:=2*π*L^2*(calibration R z0-1)
def surfaceArea(L R:ℝ)(Z P Q:ℝ→ℝ→ℝ):ℝ:=
  ∫θ in (0:ℝ)..2*π,∫r in (0:ℝ)..R,density L r (Z θ r) (P θ r) (Q θ r)
theorem arbitrary_surface_bound {L R z0:ℝ}{Z P Q:ℝ→ℝ→ℝ}(rp:0≤R)
    (zc:∀θ,ContinuousOn (Z θ) (Icc 0 R))(pc:∀θ,ContinuousOn (P θ) (Icc 0 R))
    (qc:∀θ,ContinuousOn (Q θ) (Icc 0 R))
    (zp:∀θ,∀r∈Icc 0 R,0<Z θ r)(endpt:∀θ,Z θ R=z0)
    (d:∀θ,∀r∈Ioo 0 R,HasDerivAt (Z θ) (P θ r) r)
    (hint:IntervalIntegrable (fun θ=>∫r in (0:ℝ)..R,density L r (Z θ r) (P θ r) (Q θ r)) volume 0 (2*π)):
    capArea L R z0≤surfaceArea L R Z P Q:=by
  unfold capArea surfaceArea
  have integral_eq:(∫θ in (0:ℝ)..2*π,L^2*(calibration R z0-1))=2*π*L^2*(calibration R z0-1):=by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul];ring
  rw [←integral_eq]
  apply intervalIntegral.integral_mono_on (by positivity)
  · exact continuous_const.intervalIntegrable _ _
  · exact hint
  · intro θ _
    exact arbitrary_radial_graph rp (zc θ) (pc θ) (qc θ) (zp θ) (endpt θ) (d θ)
theorem cap_pos_all {R z0:ℝ}(zp:0<z0)(r:ℝ)(hr:r∈Icc 0 R):0<cap R z0 r:=
  sqrt_pos.mpr (cap_root hr.2 hr.1 zp)
theorem true_capArea {R L z0:ℝ}(rp:0≤R)(zp:0<z0):
    surfaceArea L R (fun _=>cap R z0) (fun _=>capD R z0) (fun _ _=>0)=capArea L R z0:=by
  have zc:Continuous (cap R z0):=by unfold cap;fun_prop
  have pc:ContinuousOn (capD R z0) (Icc 0 R):=by
    unfold capD
    exact continuous_neg.continuousOn.div zc.continuousOn (fun r hr=>(cap_pos_all zp r hr).ne')
  have e:=true_cal_integral rp zc.continuousOn pc (cap_pos_all zp)
    (fun r hr=>actual_cap_jet hr.2.le hr.1.le zp)
  have endpt:cap R z0 R=z0:=by unfold cap;rw [show R^2+z0^2-R^2=z0^2 by ring,sqrt_sq zp.le]
  rw [endpt] at e
  have D:(∫r in (0:ℝ)..R,density L r (cap R z0 r) (capD R z0 r) 0)=L^2*(calibration R z0-1):=by
    rw [←e,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le rp]
    intro r hr
    exact measured_cap_equality hr.2 hr.1 zp
  unfold surfaceArea capArea
  simp only [D,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring
#print axioms arbitrary_radial_graph
#print axioms arbitrary_surface_bound
#print axioms true_capArea
end AdS5CFT4.Moduli.SchwingerDisk
