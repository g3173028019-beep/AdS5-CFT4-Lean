import AdS5CFT4.Gauge.RindlerEnergyLocal
/-! The actual KG symplectic pairing of a real solution with its Killing
time derivative. The local difference from twice the stress charge is a
spatial divergence plus the original equation, not an assumed identity
of canonical and modular energy. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler.Energy
open AdS5CFT4.Gauge.Rindler
def originalSym(L:ℝ)(F:World→ℝ)(q:World):ℝ:=
  F q*rawFlux L (d F 0) 0 q-d F 0 q*rawFlux L F 0 q
def symDensity(L:ℝ)(F:World→ℝ)(q:World):ℝ:=
  A L q*((p F q 0)^2-F q*p (d F 0) q 0)
def workFlux(L:ℝ)(F:World→ℝ)(i:Spatial)(q:World):ℝ:=
  F q*spatialMomentum L F i q

theorem actual_sym_density {L:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ):
    originalSym L F q=symDensity L F q:=by
  unfold originalSym symDensity d A
  rw [true_flux lp rp F 0,true_flux lp rp (fun q=>p F q 0) 0]
  ring

theorem spatial_momentum_differentiable {L:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)
    (H:SmoothAt F q)(i:Spatial):DifferentiableAt ℝ (spatialMomentum L F i) q:=
  (B_diff lp rp i).mul (H.gradientDiff i.succ)

theorem work_differentiable {L:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)
    (H:SmoothAt F q)(i:Spatial):DifferentiableAt ℝ (workFlux L F i) q:=
  H.diff.mul (spatial_momentum_differentiable lp rp F H i)

theorem work_partial {L:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)
    (H:SmoothAt F q)(i:Spatial):
    p (workFlux L F i) q i.succ=B L q i*(p F q i.succ)^2+
      F q*p (spatialMomentum L F i) q i.succ:=by
  unfold workFlux
  rw [partial_product H.diff (spatial_momentum_differentiable lp rp F H i)]
  unfold spatialMomentum
  ring

theorem original_local_symplectic {L M2:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)(H:SmoothAt F q):
    (∑i:Spatial,p (workFlux L F i) q i.succ)=
      2*energyAt L M2 F q-originalSym L F q+F q*rawWave L M2 F q:=by
  rw [original_wave lp rp F H,actual_sym_density lp rp F]
  simp_rw [work_partial lp rp F H]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  unfold energyAt energy symDensity wave
  ring

theorem on_shell_local_symplectic {L M2:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)(H:SmoothAt F q)
    (wave0:rawWave L M2 F q=0):
    (∑i:Spatial,p (workFlux L F i) q i.succ)=2*energyAt L M2 F q-originalSym L F q:=by
  rw [original_local_symplectic lp rp F H,wave0,mul_zero,add_zero]

#print axioms actual_sym_density
#print axioms original_local_symplectic
end AdS5CFT4.Gauge.Rindler.Energy
