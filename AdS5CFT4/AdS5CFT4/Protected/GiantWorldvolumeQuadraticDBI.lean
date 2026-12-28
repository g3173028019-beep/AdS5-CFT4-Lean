import AdS5CFT4.Protected.GiantWorldvolumeDetRead
import AdS5CFT4.Protected.GiantWorldvolumeWZ

/-! Original DBI minus RR Wess–Zumino action through its second
actual derivative in the perturbation parameter, static worldvolume
gauge, sphere-giant interior 0<sin θ,0<cos θ. The first coefficient
is the physical angular momentum total derivative sin²θ ψ̇. Both
order-χ² contributions cancel. The kinetic, gradient and mixing
terms are retained with their exact open-branch radius dependence. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Real Matrix

def actionDataAbstract(s c h v R dt ds P:ℝ):Data:=
 jsub ⟨s^4,s^4*v+4*s^3*c*h,(6*s^2*c^2-2*s^4)*h^2+4*s^3*c*h*v⟩
  (jsqrt (negativeGiantDet s c h v R dt ds P))

theorem actual_abstract_quadratic(s c h v R dt ds P:ℝ)(hs:0<s)(hc:s^2+c^2=1):
 actionDataAbstract s c h v R dt ds P=⟨0,s^2*v,(s^2*(dt-ds-R)+c^2*(v^2-P))/2+2*s*c*h*v⟩:=by
 have E:actionDataAbstract s c h v R dt ds P=
  ⟨0,s^2*(s^2+c^2)*v,(s^2*(dt-ds-R)+c^2*(s^2+c^2)*(v^2-P))/2+2*s*c*(s^2+c^2)*h*v⟩:=by
  unfold actionDataAbstract jsub jadd jneg jsqrt negativeGiantDet
  rw [show sqrt ((s^2)^4)=s^4 by rw [show (s^2)^4=(s^4)^2 by ring,sqrt_sq (by positivity)]]
  congr 1 <;> field_simp [hs.ne'] <;> ring
 rw [E,hc,mul_one,mul_one,mul_one]

def giantAction(θ:ℝ)(k:LocalMode)(t:ℝ):ℝ:=wz θ k t-sqrt (-Matrix.det (fun i j=>metric θ k t i j:Matrix (Fin 4) (Fin 4) ℝ))

def quadraticDensity(θ:ℝ)(k:LocalMode):ℝ:=
 ((sin θ)^2*(spatialTimeKin k-spatialGradientKin k-dot k.Y k.Y)+
  (cos θ)^2*(k.dpsi 0^2-azimuthGradient k))/2+2*sin θ*cos θ*k.chi*k.dpsi 0

theorem actual_giant_action_jet(θ:ℝ)(k:LocalMode)(hs:0<sin θ):
 Jet (giantAction θ k) ⟨0,(sin θ)^2*k.dpsi 0,quadraticDensity θ k⟩:=by
 have H:=jet_sub (actual_wz_jet θ k) (jet_sqrt (actual_negative_det_jet θ k) (by unfold negativeGiantDet;positivity))
 change Jet (giantAction θ k) (actionDataAbstract (sin θ) (cos θ) k.chi (k.dpsi 0) (dot k.Y k.Y)
  (spatialTimeKin k) (spatialGradientKin k) (azimuthGradient k)) at H
 rw [actual_abstract_quadratic _ _ _ _ _ _ _ _ hs (sin_sq_add_cos_sq θ)] at H
 exact H

theorem actual_quadratic_density(θ:ℝ)(k:LocalMode)(hs:0<sin θ):
 deriv (deriv (giantAction θ k)) 0=2*quadraticDensity θ k:=(actual_giant_action_jet θ k hs).second.deriv

#print axioms actual_giant_action_jet
#print axioms actual_quadratic_density
end AdS5CFT4.Protected.GiantFluct
