import AdS5CFT4.Localization.CurvatureAngleSourceJetProps
/-! Separate actual periodicity of the original-circle angle
coefficients, needed for integrating the half-shift parity. -/
noncomputable section
open Complex Real Set
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureTiltKernel (regularK)

lemma angU_per:TorusPeriodic angU:=torus_x w_periodic
lemma angV_per:TorusPeriodic angV:=torus_y w_periodic
lemma angJx_per:TorusPeriodic angJx:=torus_x jac_periodic
lemma angJy_per:TorusPeriodic angJy:=torus_y jac_periodic
lemma angX_per:TorusPeriodic angX:=torus_x z_periodic
lemma angBoth_per:TorusPeriodic angBoth:=torus_mul (torus_mul (torus_mul angU_per angV_per) angJx_per) angJy_per
lemma angLeft_per:TorusPeriodic angLeft:=torus_mul (torus_mul angU_per angV_per) angJx_per
lemma angRight_per:TorusPeriodic angRight:=torus_mul (torus_mul angU_per angV_per) angJy_per
lemma angXRight_per:TorusPeriodic angXRight:=torus_mul (torus_mul angX_per angV_per) angJy_per
lemma angL1_per:TorusPeriodic angL1:=by
  constructor <;> intro t s <;> unfold angL1
  · rw [angJx_per.x,angJy_per.x]
  · rw [angJx_per.y,angJy_per.y]
lemma angL2_per:TorusPeriodic angL2:=by
  constructor <;> intro t s <;> unfold angL2
  · rw [angJx_per.x,angJy_per.x]
  · rw [angJx_per.y,angJy_per.y]
lemma angLm_per:TorusPeriodic angLm:=by
  constructor <;> intro t s <;> unfold angLm
  · rw [angJx_per.x,angJy_per.x]
  · rw [angJx_per.y,angJy_per.y]
lemma angD_perC:TorusPeriodic uC:=by
  constructor <;> intro t s <;> rw [uC_actual,uC_actual] <;> dsimp only
  · rw [w_periodic]
  · rw [w_periodic]
lemma angD_perX(t s:ℝ):uPoint (t+1,s)=uPoint (t,s):=Complex.ofReal_injective (angD_perC.x t s)
lemma angD_perY(t s:ℝ):uPoint (t,s+1)=uPoint (t,s):=Complex.ofReal_injective (angD_perC.y t s)

lemma jRX_per(g:ℝ):JetPeriodic (jRX g):=nq_torus g qS qS_torus
lemma jRY_per(g:ℝ):JetPeriodic (jRY g):=by
  have H:=jRX_per g
  constructor
  · exact ⟨fun t s=>H.a.y s t,fun t s=>H.a.x s t⟩
  · exact ⟨fun t s=>H.b.y s t,fun t s=>H.b.x s t⟩
  · exact ⟨fun t s=>H.c.y s t,fun t s=>H.c.x s t⟩
lemma jRho_per(g:ℝ):JetPeriodic (jRho g):=nq_torus g qB qB_torus

lemma jPlus_per(g:ℝ):JetPeriodic (jPlus g):=
  fj_add_per (fj_add_per (fj_add_per (fj_add_per
    (fj_scale_per (fj_mul_per (fj_mul_per (fj_mul_per (fj_const_per _ angBoth_per) (jRY_per g)) (jRY_per g)) (expFJ_per _ angL1_per)) _)
    (fj_scale_per (fj_mul_per (fj_mul_per (fj_mul_per (fj_const_per _ angBoth_per) (jRX_per g)) (jRY_per g)) (expFJ_per _ angL2_per)) _))
    (fj_scale_per (fj_mul_per (fj_mul_per (fj_const_per _ angLeft_per) (jRY_per g)) (expFJ_per _ angL1_per)) _))
    (fj_scale_per (fj_mul_per (fj_mul_per (fj_const_per _ angRight_per) (jRY_per g)) (expFJ_per _ angL1_per)) _))
    (fj_mul_per (fj_mul_per (fj_mul_per (fj_mul_per (fj_const_per _ angRight_per) (jRho_per g)) (jRY_per g)) (jRY_per g))
      (expFJ_per _ angL1_per))
lemma jMinus_per(g:ℝ):JetPeriodic (jMinus g):=
  fj_mul_per (fj_mul_per (fj_mul_per (fj_mul_per (fj_const_per _ angRight_per) (jRho_per g)) (jRX_per g)) (jRX_per g))
    (expFJ_per _ angLm_per)
lemma jZero_per(g:ℝ):JetPeriodic (jZero g):=
  fj_add_per (fj_add_per
    (fj_scale_per (fj_mul_per (fj_mul_per (fj_const_per _ angBoth_per) (jRX_per g)) (jRY_per g)) _)
    (fj_scale_per (fj_mul_per (fj_const_per _ angXRight_per) (jRY_per g)) _))
    (fj_scale_per (fj_mul_per (fj_mul_per (fj_mul_per (fj_const_per _ angRight_per) (jRho_per g)) (jRX_per g)) (jRY_per g)) _)
lemma jKPlus_per(g:ℝ):JetPeriodic (jKPlus g):=by
  constructor
  · constructor <;> intro t s <;> unfold jKPlus <;> dsimp only
    · rw [angD_perX]
    · rw [angD_perY]
  · exact torus_scale angD_perC _
  · constructor <;>intro t s <;>unfold jKPlus <;> dsimp only
    · rw [angD_perC.x]
    · rw [angD_perC.y]
lemma jKMinus_per(g:ℝ):JetPeriodic (jKMinus g):=by
  constructor
  · constructor <;> intro t s <;> unfold jKMinus <;> dsimp only
    · rw [angD_perX]
    · rw [angD_perY]
  · constructor <;> intro t s <;> unfold jKMinus <;> dsimp only
    · rw [angD_perC.x]
    · rw [angD_perC.y]
  · constructor <;> intro t s <;> unfold jKMinus <;> dsimp only
    · rw [angD_perC.x]
    · rw [angD_perC.y]
lemma jKZero_per(g:ℝ):JetPeriodic (jKZero g):=fj_const_per _ (jKPlus_per g).a
lemma angularJet_per(g:ℝ):JetPeriodic (angularJet g):=
  fj_add_per (fj_add_per (fj_mul_per (jPlus_per g) (jKPlus_per g)) (fj_mul_per (jMinus_per g) (jKMinus_per g)))
    (fj_mul_per (jZero_per g) (jKZero_per g))

#print axioms angularJet_per
end AdS5CFT4.Localization.CurvatureNotebookBessel
