import AdS5CFT4.Moduli.LLMWaveFullDivergence
/-! Actual massless ten-dimensional scalar Laplace--Beltrami operator
on a separated stationary polar LLM mode. The round-S³ angular
eigenfunctions are hypothesis inputs; the radial, shift, and warp
factors all come from the genuine ten-coordinate density divergence. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Wave
open Matrix Real Complex
open scoped Matrix

def scalarKG(A V P M:Profile)(C D:AngularChart)(F:FullField)(t φ r y:ℝ)(p q:Point3):ℂ:=
  fullDiv A V P M C D F t φ r y p q/
    (sqrt (-(tenMetric (A r y) r (V r y) (P r y) (M r y) (C.G p) (D.G q)).det):ℂ)

def fullJet(A r y V P M ω m lp lm:ℝ)(u ur uy urr uyy:ℂ):ℂ:=
  baseJet A r y V ω m u ur uy urr uyy-
    (lp*(lp+2)/(A*P):ℝ)*u-(lm*(lm+2)/(A*M):ℝ)*u

theorem mode_differentiable(ω m:ℝ)(u:Radial)(t φ r y:ℝ)
    (hr:DifferentiableAt ℝ (fun x=>u x y) r)(hy:DifferentiableAt ℝ (u r) y):
    BaseDifferentiable (mode ω m u) t φ r y:=by
  constructor
  · exact ((phase_time ω m t φ).mul_const (u r y)).differentiableAt
  · exact ((phase_azimuth ω m t φ).mul_const (u r y)).differentiableAt
  · exact hr.const_mul _
  · exact hy.const_mul _

theorem angular_eigen_div(C:AngularChart)(Y:AngularField)(p:Point3)(l:ℝ)
    (h:angularLB C Y p= -(l*(l+2):ℝ)*Y p):
    angularDiv C Y p= (chartDensity C p:ℂ)*(-(l*(l+2):ℝ)*Y p):=by
  have hn:chartDensity C p≠0:= (sqrt_pos.mpr (C.detPos p)).ne'
  unfold angularLB at h
  have hc:((chartDensity C p:ℝ):ℂ)≠0:=by exact_mod_cast hn
  exact (div_eq_iff hc).mp h |>.trans (mul_comm _ _)

theorem separated_scalar_KG(A V P M:Profile)(C D:AngularChart)(ω m lp lm:ℝ)
    (u:Radial)(Y Z:AngularField)(t φ r y:ℝ)(p q:Point3)(rp:0<r)(yp:0<y)
    (ap:∀r y,0<r→0<y→0<A r y)(pm:∀r y,0<r→0<y→P r y*M r y=y^2)
    (pp:0<P r y)(mp:0<M r y)
    (hr:∀r y,DifferentiableAt ℝ (fun x=>u x y) r)
    (hy:∀r y,DifferentiableAt ℝ (u r) y)
    (hY:∀p j,DifferentiableAt ℝ (fun s=>Y (Function.update p j s)) (p j))
    (hZ:∀q j,DifferentiableAt ℝ (fun s=>Z (Function.update q j s)) (q j))
    {urr uyy:ℂ}(hrr:HasDerivAt (fun s=>radialD u s y) urr r)(hyy:HasDerivAt (heightD u r) uyy y)
    (eY:angularLB C Y p= -(lp*(lp+2):ℝ)*Y p)
    (eZ:angularLB D Z q= -(lm*(lm+2):ℝ)*Z q):
    scalarKG A V P M C D (factorField (mode ω m u) Y Z) t φ r y p q=
      (A r y:ℂ)*phase ω m t φ*(Y p*Z q)*
        fullJet (A r y) r y (V r y) (P r y) (M r y) ω m lp lm
          (u r y) (radialD u r y) (heightD u r y) urr uyy:=by
  rw [scalarKG,factor_full_div A V P M C D _ Y Z t φ r y p q rp yp ap pm
      (fun t φ r y _ _=>mode_differentiable ω m u t φ r y (hr r y) (hy r y)) hY hZ,
    true_volume (ap r y rp yp) rp yp (pm r y rp yp) _ _ _ (C.detPos _) (D.detPos _),
    separated_base_div A V ω m u t φ rp yp (fun r y rp yp=>(ap r y rp yp).ne') (fun s=>hr s y)
      (fun s=>hy r s) hrr hyy,angular_eigen_div C Y p lp eY,angular_eigen_div D Z q lm eZ]
  have an:A r y≠0:=(ap r y rp yp).ne'
  have cn:chartDensity C p≠0:=(sqrt_pos.mpr (C.detPos p)).ne'
  have dn:chartDensity D q≠0:=(sqrt_pos.mpr (D.detPos q)).ne'
  unfold angFactor angularVolume density spaceCoeff fullJet mode
  change _=_
  rw [←show chartDensity C p=sqrt (C.G p).det by rfl,←show chartDensity D q=sqrt (D.G q).det by rfl]
  push_cast
  field_simp [show ((A r y:ℝ):ℂ)≠0 by exact_mod_cast an,
    show ((P r y:ℝ):ℂ)≠0 by exact_mod_cast pp.ne',show ((M r y:ℝ):ℂ)≠0 by exact_mod_cast mp.ne',
    show ((r:ℝ):ℂ)≠0 by exact_mod_cast rp.ne',show ((y:ℝ):ℂ)≠0 by exact_mod_cast yp.ne',
    show ((chartDensity C p:ℝ):ℂ)≠0 by exact_mod_cast cn,
    show ((chartDensity D q:ℝ):ℂ)≠0 by exact_mod_cast dn] <;>ring

#print axioms mode_differentiable
#print axioms angular_eigen_div
#print axioms separated_scalar_KG
end AdS5CFT4.Moduli.LLM.Wave
