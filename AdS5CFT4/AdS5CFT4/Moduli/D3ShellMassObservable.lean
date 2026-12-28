import AdS5CFT4.Moduli.D3ShellNeutralHaar
/-! General exact measured squared-W-mass observable on the true
uniform S5 source shell. Reuse the independently checked radial
coordinate and Jacobian, allowing stress and scalar observables to
use one common physical geometric measure. -/
noncomputable section
namespace AdS5CFT4.Moduli.ShellNeutral
open Real Set Filter MeasureTheory Metric
open AdS5CFT4.Moduli.Multi.Shell AdS5CFT4.Moduli.Multi.Shell.Mass
open scoped ENNReal Interval Topology InnerProductSpace

local instance : IsFiniteMeasure sphereMeasure :=
 inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

def shellObservable(v:ℝ)(F:ℝ→ℝ)(u:FiveSphere):ℝ:=
 (∫ω:FiveSphere,F (wMass v u ω^2) ∂sphereMeasure)/π^3

theorem actual_shell_observable_angular(v:ℝ)(F:ℝ→ℝ)(C:Continuous F)
 (P:∀s,0≤F s)(u:FiveSphere):
 shellObservable v F u=(8/(3*π))*∫θ in (0:ℝ)..π,sin θ^4*F (massCoord v θ^2):=by
 let f:ℝ→ℝ:=fun x=>F (2*v^2*(1-x))
 have M:Measurable f:=C.measurable.comp (by fun_prop)
 have H:=actual_sphere_angular_measure u.val (mem_sphere_zero_iff_norm.mp u.property)
   (fun x=>ENNReal.ofReal (f x)) M.ennreal_ofReal
 have Ey(ω:FiveSphere):f (inner ℝ u.val ω.val)=F (wMass v u ω^2):=by
  dsimp [f];rw [actual_wMass_sq]
 have Et(θ:ℝ):f (cos θ)=F (massCoord v θ^2):=by
  dsimp [f];rw [show massCoord v θ^2=2*v^2*(1-cos θ) from cutoff_square v θ]
 have A:angularMoment (fun x=>ENNReal.ofReal (f x))=
    ENNReal.ofReal (∫θ in (0:ℝ)..π,sin θ^4*F (massCoord v θ^2)):=by
  unfold angularMoment
  have E(θ:ℝ):ENNReal.ofReal (sin θ^4)*ENNReal.ofReal (f (cos θ))=
    ENNReal.ofReal (sin θ^4*F (massCoord v θ^2)):=by
   rw [←ENNReal.ofReal_mul (by positivity : 0≤sin θ^4),Et]
  simp_rw [E]
  have T:Continuous (fun θ=>sin θ^4*F (massCoord v θ^2)):=
   (continuous_sin.pow 4).mul (C.comp (by unfold massCoord;fun_prop))
  have I:IntegrableOn _ (Ioo (0:ℝ) π):=(T.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [←ofReal_integral_eq_lintegral_ofReal I
   (ae_of_all _ fun θ=>mul_nonneg (by positivity) (P _)),
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le Real.pi_pos.le]
 rw [A] at H
 simp_rw [Ey] at H
 have R:Measurable (fun ω:FiveSphere=>F (wMass v u ω^2)):=by
  simp_rw [←Ey];exact M.comp (by fun_prop)
 have J:(∫ω:FiveSphere,F (wMass v u ω^2) ∂sphereMeasure)=
    area5.toReal*(∫θ in (0:ℝ)..π,sin θ^4*F (massCoord v θ^2)):=by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω=>P _) R.aestronglyMeasurable,H,
   ENNReal.toReal_mul,ENNReal.toReal_ofReal
     (intervalIntegral.integral_nonneg Real.pi_pos.le (fun θ _=>mul_nonneg (by positivity) (P _)))]
 unfold shellObservable
 rw [J]
 have T:=total_area_relation u
 have E:area5.toReal/(π^3)=8/(3*π):=by
  field_simp [pi_ne_zero]
  have G:(3*area5.toReal-8*π^2)*π=0:=by linear_combination -8*T
  have Z:3*area5.toReal-8*π^2=0:=(mul_eq_zero.mp G).resolve_right pi_ne_zero
  linarith
 rw [←E]
 ring

theorem actual_shell_observable_mass {v:ℝ}(vp:0<v)(F:ℝ→ℝ)(C:Continuous F)
 (P:∀s,0≤F s)(u:FiveSphere):
 shellObservable v F u=(8/(3*π))*∫m in (0:ℝ)..2*v,massJac v m*F (m^2):=by
 rw [actual_shell_observable_angular v F C P u]
 have E:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
  (f:=massCoord v) (f':=fun θ=>v*cos (θ/2))
  (g:=fun m=>massJac v m*F (m^2)) (a:=0) (b:=π)
  (by unfold massCoord;fun_prop) (fun θ _=>actual_mass_jet v θ)
  (fun θ ht=>by
    simp only [min_eq_left Real.pi_pos.le,max_eq_right Real.pi_pos.le] at ht
    exact mul_nonneg vp.le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [ht.1,Real.pi_pos],by linarith [ht.2]⟩))
 have A:massCoord v 0=0:=by simp [massCoord]
 have B:massCoord v π=2*v:=by simp [massCoord]
 rw [A,B] at E
 congr 1
 rw [←E]
 apply intervalIntegral.integral_congr
 intro θ ht
 rw [uIcc_of_le Real.pi_pos.le] at ht
 simp only [Function.comp_apply]
 rw [mul_right_comm,actual_mass_jac vp ht]

#print axioms actual_shell_observable_angular
#print axioms actual_shell_observable_mass
end AdS5CFT4.Moduli.ShellNeutral
