import AdS5CFT4.Perturbative.QSCNLONegativeAnalyticRead
import AdS5CFT4.Perturbative.QSCNLOMuBoundaryRows

/-! Actual Γ′ convolution in the complex rapidity plane: not
a separate upper-sheet series. Its measured negative Laurent
data have the same exact source evaluation used in the
literal five μ jumps, on every off-integer horizontal strip. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex
open AdS5CFT4.Perturbative.QSC.GammaPrime
open AdS5CFT4.Perturbative.QSC.ShortCut (exterior exterior_spec slit)
open AdS5CFT4.Perturbative.QSC.SmallSpin (Arem Brem Crem Drem)
set_option backward.isDefEq.respectTransparency false

theorem physical_inv_inDisk(g:ℝ)(G:0<g){u:ℂ}{k:ℤ}(U:u∈imStrip k):
    ‖(exterior g u)⁻¹‖<1:=by
  rw [norm_inv,inv_lt_one₀ (lt_trans zero_lt_one (exterior_spec g u G (imStrip_slit g U)).1)]
  exact (exterior_spec g u G (imStrip_slit g U)).1

theorem gammaExterior_shift(g:ℝ)(G:0<g){u:ℂ}{k:ℤ}(U:u∈imStrip k)(d:Data):
    gammaExterior g d (u+I)-gammaExterior g d u=negEval d (exterior g u)⁻¹:=
  actual_gammaPrime_shift g G U _ (negCoeff_abs _ d.absSum)

theorem gamma_wpow_shift(g:ℝ)(G:0<g){u:ℂ}{k:ℤ}(U:u∈imStrip k)(n:ℕ)(N:0<n):
    gammaExterior g (wpow n) (u+I)-gammaExterior g (wpow n) u=((exterior g u)⁻¹)^n:=by
  rw [gammaExterior_shift g G U,wpow_eval N (physical_inv_inDisk g G U)]

theorem gamma_aData_shift(g:ℝ)(G:0<g){u:ℂ}{k:ℤ}(U:u∈imStrip k)(c:ℝ)(C:0<c):
    gammaExterior g (aData c C) (u+I)-gammaExterior g (aData c C) u=
      ((exterior g u)⁻¹)^2*Arem c (exterior g u)⁻¹:=by
  rw [gammaExterior_shift g G U,aData_eval c C (physical_inv_inDisk g G U)]

theorem gamma_bData_shift(g:ℝ)(G:0<g){u:ℂ}{k:ℤ}(U:u∈imStrip k)(c:ℝ)(C:0<c):
    gammaExterior g (bData c C) (u+I)-gammaExterior g (bData c C) u=
      ((exterior g u)⁻¹)^2*Brem c (exterior g u)⁻¹:=by
  rw [gammaExterior_shift g G U,bData_eval c C (physical_inv_inDisk g G U)]

theorem gamma_cData_shift(g:ℝ)(G:0<g){u:ℂ}{k:ℤ}(U:u∈imStrip k)(c:ℝ)(C:0<c):
    gammaExterior g (cData c C) (u+I)-gammaExterior g (cData c C) u=
      ((exterior g u)⁻¹)^2*Crem c (exterior g u)⁻¹:=by
  rw [gammaExterior_shift g G U,cData_eval c C (physical_inv_inDisk g G U)]

theorem gamma_dData_shift(g:ℝ)(G:0<g){u:ℂ}{k:ℤ}(U:u∈imStrip k)(c:ℝ)(C:0<c):
    gammaExterior g (dData c C) (u+I)-gammaExterior g (dData c C) u=
      ((exterior g u)⁻¹)^2*Drem c (exterior g u)⁻¹:=by
  rw [gammaExterior_shift g G U,dData_eval c C (physical_inv_inDisk g G U)]

#print axioms gammaExterior_shift
#print axioms gamma_aData_shift
#print axioms gamma_bData_shift
#print axioms gamma_cData_shift
#print axioms gamma_dData_shift
end AdS5CFT4.Perturbative.QSC.NLOLaurent
