import AdS5CFT4.Gauge.MagneticNullQuadrature
import AdS5CFT4.Gauge.MagneticWallEquations

/-! Reuse the genuine older neutral magnetic-wall Einstein equations
rather than proving that background twice. AdS units L=1 in the older
module. This binds the new exact charged quadrature to that verified
background equation, without redoing its cold global shooting chain. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull
open AdS5CFT4.Gauge.MagneticWall (einstein reduced rr aEq vEq)

theorem actual_old_base {P W B A V a b:ℝ} (hp:0<P) (hw:0<W) :
    einstein P W B A V a b ↔ BaseEq 1 B W A V a b := by
  rw [reduced P W B A V a b hp hw]
  unfold rr aEq vEq BaseEq EA EV
  norm_num
  constructor <;>rintro ⟨h1,h2,h3⟩
  · refine ⟨?_,?_,?_⟩ <;> nlinarith
  · refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem actual_charged_from_old (Q:Fields) (B j0 d0 h0:ℝ)
    (old:∀rho,einstein (Q.p rho) (Q.w rho) B (Q.A rho) (Q.V rho)
       (Q.a rho) (Q.b rho)) (rho:ℝ) :
    Einstein (charged Q B j0 d0 h0) 1 B (electric Q B j0 rho) rho ∧
    Maxwell (charged Q B j0 d0 h0) B (electric Q B j0) rho :=
  original_charged_family Q 1 B j0 d0 h0
    (fun t=>(actual_old_base (Q.hp t) (Q.hw t)).mp (old t)) rho

#print axioms actual_old_base
#print axioms actual_charged_from_old
end AdS5CFT4.Gauge.MagneticNull
