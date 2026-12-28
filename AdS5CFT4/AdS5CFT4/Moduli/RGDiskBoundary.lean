import AdS5CFT4.Moduli.RGDiskLocal
/-! Integrate the actual local polar divergence with the boundary measure. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk
open Real Set MeasureTheory
open scoped Topology Interval
private theorem rcontT {w:ℝ}(wp:0<w)(u s:ℝ):Continuous (radialD u w s):=by
  have d:Continuous (D u w s):=by unfold D;fun_prop
  have n:Continuous (fun t=>(2*s-u*cos t)*D u w s t-2*s*(s-u*cos t)^2):=by unfold D;fun_prop
  exact n.div (d.pow 2) (fun t=>pow_ne_zero _ (D_pos wp u s t).ne')
private theorem rcontS {w:ℝ}(wp:0<w)(u t:ℝ):Continuous (fun s=>radialD u w s t):=by
  have d:Continuous (fun s=>D u w s t):=by unfold D;fun_prop
  have n:Continuous (fun s=>(2*s-u*cos t)*D u w s t-2*s*(s-u*cos t)^2):=by unfold D;fun_prop
  exact n.div (d.pow 2) (fun s=>pow_ne_zero _ (D_pos wp u s t).ne')
set_option maxHeartbeats 350000 in
theorem angular_radial {w:ℝ}(wp:0<w)(u s:ℝ):
    (∫t in -π..π,radialD u w s t)=2*w^2*(∫t in -π..π,raw u w s t):=by
  have c:Continuous (radialD u w s):=rcontT wp u s
  have I:(∫t in -π..π,radialD u w s t+angularD u w s t)=2*w^2*(∫t in -π..π,raw u w s t):=by
    rw [show (fun t=>radialD u w s t+angularD u w s t)=fun t=>2*w^2*raw u w s t from funext (actual_divergence wp u s),intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add (c.intervalIntegrable (-π) π) ((angularD_cont wp u s).intervalIntegrable (-π) π),angular_flux_zero wp u s,add_zero] at I
  exact I
theorem actual_swap {a w:ℝ}(ap:0<a)(wp:0<w)(u:ℝ):
    (∫s in (0:ℝ)..a,∫t in -π..π,radialD u w s t)=∫t in -π..π,∫s in (0:ℝ)..a,radialD u w s t:=by
  have pp:(-π:ℝ)≤π:=by linarith [pi_pos]
  have c:=radialD_cont wp u
  have h:IntegrableOn (fun z:ℝ×ℝ=>radialD u w z.1 z.2) (Icc 0 a ×ˢ Icc (-π) π):=
    c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have I:IntegrableOn (fun z:ℝ×ℝ=>radialD u w z.1 z.2) (Ioc 0 a ×ˢ Ioc (-π) π):=
    h.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict] at I
  simp_rw [intervalIntegral.integral_of_le ap.le,intervalIntegral.integral_of_le pp]
  exact integral_integral_swap I
set_option maxHeartbeats 350000 in
theorem disk_boundary {a w:ℝ}(ap:0<a)(wp:0<w)(u:ℝ):
    2*w^2*(∫s in (0:ℝ)..a,∫t in -π..π,raw u w s t)=∫t in -π..π,radialFlux u w a t:=by
  rw [←intervalIntegral.integral_const_mul]
  have e:(∫s in (0:ℝ)..a,2*w^2*(∫t in -π..π,raw u w s t))=(∫s in (0:ℝ)..a,∫t in -π..π,radialD u w s t):=by
    apply intervalIntegral.integral_congr;intro s _;exact (angular_radial wp u s).symm
  rw [e,actual_swap ap wp]
  apply intervalIntegral.integral_congr;intro t ht
  have c:Continuous (fun s=>radialD u w s t):=rcontS wp u t
  change (∫s in (0:ℝ)..a,radialD u w s t)=radialFlux u w a t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>radial_jet wp u s t) (c.intervalIntegrable 0 a)]
  simp [radialFlux]
#print axioms disk_boundary
end AdS5CFT4.Moduli.RGWall.Disk
