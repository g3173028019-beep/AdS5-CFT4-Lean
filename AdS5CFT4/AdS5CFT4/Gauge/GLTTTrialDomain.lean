import AdS5CFT4.Gauge.GLTTTrialIntegral
/-! Genuine finite norm and finite gradient/curvature integrals
of the Euclidean trial, not just cancellation of individually
divergent densities. The original positive measure is r³ dr
times the finite time and unit S³ volumes. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTT
open Real MeasureTheory Set
open AdS5CFT4.Moduli.Global
theorem norm_integrable {H:ℝ}(hp:0<H):
    IntegrableOn (fun u=>u^3*normH H u) (Ioi H):=by
  have J:IntegrableOn (fun u:ℝ=>10/3*H^10*(1/u^7)) (Ioi H):=
    (invPow_integrable hp (by norm_num:1<7)).const_mul _
  apply J.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [normH_exact]
  unfold psi;field_simp [(hp.trans hu).ne'] <;>ring

theorem actual_grad_density {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u):
    u^3*gradNorm (F L (mass L H)) H u=
      100*H^10*(1/u^9+1/L^2*(1/u^7)-mass L H*(1/u^11)):=by
  have up:=hp.trans hu
  rw [actual_gradient up (exterior_lapse_pos lp hp hu) (dF L (mass L H) up)]
  unfold psi F
  field_simp [lp.ne',up.ne'] <;>ring

theorem grad_integrable {L H:ℝ}(lp:0<L)(hp:0<H):
    IntegrableOn (fun u=>u^3*gradNorm (F L (mass L H)) H u) (Ioi H):=by
  have A:=invPow_integrable hp (by norm_num:1<9)
  have B:IntegrableOn (fun u:ℝ=>1/L^2*(1/u^7)) (Ioi H):=
    (invPow_integrable hp (by norm_num:1<7)).const_mul _
  have C:IntegrableOn (fun u:ℝ=>mass L H*(1/u^11)) (Ioi H):=
    (invPow_integrable hp (by norm_num:1<11)).const_mul _
  apply (((A.add B).sub C).const_mul (100*H^10)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact (actual_grad_density lp hp hu).symm

theorem actual_curv_density {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u):
    u^3*curvatureWork (F L (mass L H)) H u=
      H^10*(10/(3*L^2)*(1/u^7)+50*mass L H/3*(1/u^11)):=by
  have up:=hp.trans hu
  rw [actual_curvature_work lp up (exterior_lapse_pos lp hp hu)]
  unfold psi
  field_simp [lp.ne',up.ne'] <;>ring

theorem curvature_integrable {L H:ℝ}(lp:0<L)(hp:0<H):
    IntegrableOn (fun u=>u^3*curvatureWork (F L (mass L H)) H u) (Ioi H):=by
  have B:IntegrableOn (fun u:ℝ=>10/(3*L^2)*(1/u^7)) (Ioi H):=
    (invPow_integrable hp (by norm_num:1<7)).const_mul _
  have C:IntegrableOn (fun u:ℝ=>50*mass L H/3*(1/u^11)) (Ioi H):=
    (invPow_integrable hp (by norm_num:1<11)).const_mul _
  apply ((B.add C).const_mul (H^10)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact (actual_curv_density lp hp hu).symm

#print axioms norm_integrable
#print axioms grad_integrable
#print axioms curvature_integrable
end AdS5CFT4.Gauge.GLTT
