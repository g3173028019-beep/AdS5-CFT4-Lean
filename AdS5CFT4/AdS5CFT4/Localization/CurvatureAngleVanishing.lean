import AdS5CFT4.Localization.CurvatureAnglePhysicalBinding
import AdS5CFT4.Localization.CurvatureAngleSourceJetPeriodic
/-! The actual zeroth and first angular integrated terms
vanish at every fixed positive coupling. Zeroth uses
inversion of one genuine loop circle; first uses actual
half-period parity and product-circle translation. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (z zinv w jac circle2)
open AdS5CFT4.Localization.CurvatureTiltKernel (regularK hKernel)
open AdS5CFT4.Localization.SchurGas (circle)

def zeroAngleDensity(g:ℝ)(p:Point):ℂ:=
    jac p.1*(-2*w p.1*w p.2*jac p.2*(rAll g 0 p.2)^2+
      2*w p.1*w p.2*rAll g 0 p.2-2*w p.2*jac p.2*rAll g 0 p.2)*
        regularK (g*uPoint p)

lemma angle0_identity(g:ℝ)(G:0<g)(p:Point):(angularJet g).a p=angularDensity g 0 p:=by
  have A:0∈Icc (-(g/2)) (g/2):=⟨by linarith,by linarith⟩
  have E:angularDensity g 0 p=(angularJet g).a p+(0:ℂ)*(angularJet g).b p+
     (0:ℂ)^2*((angularJet g).c p+(angularExpansion g G).rem 0 p):=by
    simpa only [Complex.ofReal_zero] using (angularExpansion g G).identity 0 A p
  simpa using E.symm

lemma angle0_factor(g:ℝ)(G:0<g)(p:Point):(angularJet g).a p=zeroAngleDensity g p:=by
  rw [angle0_identity g G]
  have H:|(0:ℝ)/g|<π:=by simp [Real.pi_pos]
  unfold angularDensity
  rw [angular_plus_bind g 0 G H p,angular_minus_bind g 0 G H p,angular_zero_bind g 0 G H p]
  simp only [zero_div]
  have R:rhoAll g 0=0:=by
    unfold rhoAll
    have E:sourceI 2 g 0=0:=by
      rw [actual_tilted_Bessel _ _ _ (by simp [Real.pi_pos])]
      simp [normalized,factor]
    rw [E,Complex.ofReal_zero,zero_div]
  unfold hKernel
  simp only [Complex.ofReal_zero,zero_mul,zero_pow (by decide:2≠0),add_zero,neg_zero]
  unfold plusSeparated minusSeparated zeroSeparated srcA srcB srcC srcD srcE srcF srcX srcY
    ePlus eMinus zeroAngleDensity
  rw [R]
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,add_zero,sub_zero]
  unfold jac w
  ring

lemma zeroAngle_inversion(g t s:ℝ):zeroAngleDensity g (-t,s)= -zeroAngleDensity g (t,s):=by
  unfold zeroAngleDensity
  dsimp only
  rw [jac_inversion,w_inversion]
  have E:uPoint (-t,s)=uPoint (t,s):=by
    unfold uPoint;dsimp only
    rw [show 2*π*(-t)=-(2*π*t) by ring,Real.cos_neg]
  rw [E]
  ring
lemma zeroAngle_per(g s:ℝ):Function.Periodic (fun t=>zeroAngleDensity g (t,s)) 1:=by
  intro t
  unfold zeroAngleDensity
  dsimp only
  rw [jac_periodic,w_periodic,angD_perX]

theorem angular_constant_zero(g:ℝ)(G:0<g):(∫p,(angularJet g).a p ∂circle2)=0:=by
  have C:Continuous (zeroAngleDensity g):=by
    rw [show zeroAngleDensity g=(angularJet g).a by funext p;exact (angle0_factor g G p).symm]
    exact (angularExpansion g G).a_cont
  have A:Integrable (zeroAngleDensity g) circle2:=circle_integrable C
  simp_rw [angle0_factor g G]
  unfold circle2 at *
  rw [integral_prod_symm _ A]
  have E(s:ℝ):(∫t,zeroAngleDensity g (t,s) ∂circle)=0:=by
    have L:=inversion_integral (fun t=>zeroAngleDensity g (t,s)) (zeroAngle_per g s)
    simp_rw [zeroAngle_inversion,integral_neg] at L
    linear_combination (-1/2:ℂ)*L
  simp_rw [E,integral_zero]

theorem angular_linear_zero(g:ℝ)(G:0<g):(∫p,(angularJet g).b p ∂circle2)=0:=by
  apply odd_torus_zero _ (angularExpansion g G).b_cont (angularJet_per g).b
  intro p
  simpa using (angularJet_par g).b p

#print axioms angular_constant_zero
#print axioms angular_linear_zero
end AdS5CFT4.Localization.CurvatureNotebookBessel
