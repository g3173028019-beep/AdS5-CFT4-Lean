import AdS5CFT4.Moduli.SchwingerFreeJacobi
import AdS5CFT4.Moduli.SchwingerFreeMovingIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual real Fourier normal graphs and their quadratic angular
measure. No identification of a formal mode weight with a
physical polar derivative is made without derivative jets. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerFree
open Real Set MeasureTheory
open scoped Interval

def fourierF(m:ℕ)(g:ℝ→ℝ)(s θ:ℝ):ℝ:=sinh s*g s*cos ((m:ℝ)*θ)
def fourierP(m:ℕ)(g gp:ℝ→ℝ)(s θ:ℝ):ℝ:=(cosh s*g s+sinh s*gp s)*cos ((m:ℝ)*θ)
def fourierQ(m:ℕ)(g:ℝ→ℝ)(s θ:ℝ):ℝ:= -(m:ℝ)*g s*sin ((m:ℝ)*θ)

theorem actual_fourier_jet(m:ℕ)(g gp:ℝ→ℝ)(s θ:ℝ)(h:HasDerivAt g (gp s) s):
    HasDerivAt (fun u=>fourierF m g u θ) (fourierP m g gp s θ) s ∧
    HasDerivAt (fourierF m g s) (sinh s*fourierQ m g s θ) θ:=by
  constructor
  · exact (actual_mode_profile g gp s h).mul_const _
  · have J:=(((hasDerivAt_id' θ).const_mul (m:ℝ)).cos).const_mul (sinh s*g s)
    convert J using 1
    · rfl
    · unfold fourierQ;ring

theorem real_cos_norm {m:ℕ}(hm:0<m):
    (∫θ in (0:ℝ)..2*π,cos ((m:ℝ)*θ)^2)=π:=by
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  have E:sin ((m:ℝ)*(2*π))=0:=by
    rw [show (m:ℝ)*(2*π)=((2*m:ℕ):ℝ)*π by push_cast;ring,sin_nat_mul_pi]
  rw [intervalIntegral.integral_comp_mul_left (c:=(m:ℝ)) (fun t=>cos t^2) mp.ne',
    integral_cos_sq,mul_zero,E,sin_zero]
  simp only [smul_eq_mul]
  field_simp [mp.ne']
  <;>ring

theorem real_sin_norm {m:ℕ}(hm:0<m):
    (∫θ in (0:ℝ)..2*π,sin ((m:ℝ)*θ)^2)=π:=by
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  have E:sin ((m:ℝ)*(2*π))=0:=by
    rw [show (m:ℝ)*(2*π)=((2*m:ℕ):ℝ)*π by push_cast;ring,sin_nat_mul_pi]
  rw [intervalIntegral.integral_comp_mul_left (c:=(m:ℝ)) (fun t=>sin t^2) mp.ne',
    integral_sin_sq,mul_zero,E,sin_zero]
  simp only [smul_eq_mul]
  field_simp [mp.ne']
  <;>ring

def fourierDensity(m:ℕ)(g gp:ℝ→ℝ)(s θ:ℝ):ℝ:=
  sinh s*(fourierP m g gp s θ^2+fourierQ m g s θ^2+2*fourierF m g s θ^2)
def fourierHessian(m:ℕ)(U:ℝ)(g gp:ℝ→ℝ):ℝ:=
  ∫θ in (0:ℝ)..2*π,(∫s in (0:ℝ)..U,fourierDensity m g gp s θ)-
    cosh U*(fourierF m g U θ)^2

def radialPart(g gp:ℝ→ℝ)(s:ℝ):ℝ:=
  sinh s*((cosh s*g s+sinh s*gp s)^2+2*(sinh s*g s)^2)
def angularPart(m:ℕ)(g:ℝ→ℝ)(s:ℝ):ℝ:=sinh s*(m:ℝ)^2*(g s)^2

theorem actual_angular_reduce {m:ℕ}(mp:0<m)(U:ℝ)(g gp:ℝ→ℝ)
    (gc:Continuous g)(pc:Continuous gp):
    fourierHessian m U g gp=π*modeQ m U g gp:=by
  have RC:Continuous (radialPart g gp):=by unfold radialPart;fun_prop
  have AC:Continuous (angularPart m g):=by unfold angularPart;fun_prop
  have E(θ:ℝ):(∫s in (0:ℝ)..U,fourierDensity m g gp s θ)=
      cos ((m:ℝ)*θ)^2*(∫s in (0:ℝ)..U,radialPart g gp s)+
      sin ((m:ℝ)*θ)^2*(∫s in (0:ℝ)..U,angularPart m g s):=by
    have H(s:ℝ):fourierDensity m g gp s θ=
        cos ((m:ℝ)*θ)^2*radialPart g gp s+sin ((m:ℝ)*θ)^2*angularPart m g s:=by
      unfold fourierDensity fourierF fourierP fourierQ radialPart angularPart;ring
    simp_rw [H]
    rw [intervalIntegral.integral_add
      ((RC.const_mul _).intervalIntegrable _ _) ((AC.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have L(θ:ℝ):((∫s in (0:ℝ)..U,fourierDensity m g gp s θ)-cosh U*(fourierF m g U θ)^2)=
      ((∫s in (0:ℝ)..U,radialPart g gp s)-cosh U*(sinh U*g U)^2)*cos ((m:ℝ)*θ)^2+
      (∫s in (0:ℝ)..U,angularPart m g s)*sin ((m:ℝ)*θ)^2:=by
    rw [E]
    unfold fourierF
    ring
  unfold fourierHessian
  simp_rw [L]
  have C:Continuous (fun θ:ℝ=>cos ((m:ℝ)*θ)^2):=by fun_prop
  have S:Continuous (fun θ:ℝ=>sin ((m:ℝ)*θ)^2):=by fun_prop
  rw [intervalIntegral.integral_add ((C.const_mul _).intervalIntegrable _ _) ((S.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,real_cos_norm mp,real_sin_norm mp]
  unfold modeQ
  have K(s:ℝ):modeDensity m s (g s) (gp s)=radialPart g gp s+angularPart m g s:=by
    unfold modeDensity radialPart angularPart;ring
  simp_rw [K]
  rw [intervalIntegral.integral_add (RC.intervalIntegrable _ _) (AC.intervalIntegrable _ _)]
  ring

#print axioms actual_fourier_jet
#print axioms real_cos_norm
#print axioms real_sin_norm
#print axioms actual_angular_reduce
end AdS5CFT4.Moduli.SchwingerFree
