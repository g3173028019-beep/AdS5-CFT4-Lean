import AdS5CFT4.Gauge.GLTTTrialGradient
import AdS5CFT4.Gauge.GLTTTrialSectional
/-! Actual shifted TT Lichnerowicz quadratic density in the chosen
smooth diagonal trial. For the usual Levi-Civita Riemann symmetries,
the true diagonal contraction R_acbd h^ab h^cd is twice the sum
over unordered sectional planes. No extra Ricci term is present
in the Einstein-shifted operator −∇²−2Riem, previously derived in
IIBKKTensorLichnerowicz. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTT
open Real
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global
open scoped BigOperators
def curvatureWork(f:ℝ→ℝ)(H u:ℝ):ℝ:=
  2*(sectionRaw f u v r*(psi H u)^2+
    ∑i:Fin 3,(sectionRaw f u v (x i)+sectionRaw f u r (x i))*(psi H u)*(-2*psi H u/3))+
    (2*(sectionRaw f u (x 0) (x 1)+sectionRaw f u (x 0) (x 2)+sectionRaw f u (x 1) (x 2)))*(-2*psi H u/3)^2

theorem actual_curvature_work {L m u:ℝ}(lp:0<L)(up:0<u)(fp:0<F L m u)(H:ℝ):
    curvatureWork (F L m) H u=(10/(3*L^2)+50*m/(3*u^4))*(psi H u)^2:=by
  unfold curvatureWork
  rw [section_vr up fp (fun t ht=>dF L m ht) (ddF L m up)]
  simp_rw [section_ra up fp (fun t ht=>dF L m ht) (ddF L m up),
    section_va up fp (dF L m up),section_ang up fp (dF L m up)]
  norm_num [Fin.sum_univ_three,F,FD,FDD]
  field_simp [up.ne',lp.ne'];ring

def shiftedDensity(L H r m2:ℝ):ℝ:=
  r^3*(gradNorm (F L (mass L H)) H r-2*curvatureWork (F L (mass L H)) H r+
    m2*normH H r)

theorem exterior_lapse_pos {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u):
    0<F L (mass L H) u:=by
  have up:=hp.trans hu
  have E:F L (mass L H) u=(u-H)*(u+H)*(1+(u^2+H^2)/L^2)/u^2:=by
    unfold F mass;field_simp [up.ne',lp.ne'];ring
  rw [E];positivity

theorem actual_measure(L m u:ℝ)(up:0<u)(fp:0<F L m u):
    (eDiag (F L m) u v)*(eDiag (F L m) u r)*
      (∏i:Fin 3,eDiag (F L m) u (x i))=u^6:=by
  norm_num [eDiag,Fin.prod_univ_three]
  field_simp [fp.ne']

theorem actual_density_formula {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)(m2:ℝ):
    shiftedDensity L H u m2=
      H^10*(100/u^9+(280/(3*L^2)+10*m2/3)/u^7-400*mass L H/(3*u^11)):=by
  have up:=hp.trans hu
  have fp:=exterior_lapse_pos lp hp hu
  unfold shiftedDensity
  rw [actual_gradient up fp (dF L (mass L H) up),actual_curvature_work lp up fp,normH_exact]
  unfold psi F
  field_simp [up.ne',lp.ne'];ring

#print axioms actual_curvature_work
#print axioms actual_density_formula
end AdS5CFT4.Gauge.GLTT
