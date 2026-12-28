import AdS5CFT4.Perturbative.DefectTransferRadicalJet
import AdS5CFT4.Perturbative.DefectKonishiUnitNormalization

/-! Actual right jet of the reduced rational auxiliary transfer
in arXiv:1704.07386v2 Eq.(14),(15), at the moving length-four
SU2 Konishi root. The separately measured paired Gaudin ratio is
stationary to first order. The finite k sum after extracting
Q-ratio denominator also has zero derivative. The remaining
positive square-root factor produces exactly +10 times tree.
The full flux factor beyond first order and wrapping are not inputs. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTransfer
open Real Set Finset

def kinematicRoot(x:ℝ):ℝ:=Real.sqrt (sPath x*(sPath x+1/4))
theorem kinetic_zero:kinematicRoot 0=1/6:=by
  unfold kinematicRoot
  rw [sPath_zero,show (1/12:ℝ)*(1/12+1/4)=(1/6)^2 by norm_num,Real.sqrt_sq_eq_abs]
  norm_num

theorem kinetic_jet:HasDerivAt kinematicRoot (5/3) 0:=by
  have T:=sPath_jet.mul (sPath_jet.add_const (1/4))
  have J:=T.sqrt (by simp only [Pi.mul_apply];rw [sPath_zero];norm_num)
  convert J using 1
  · rfl
  · simp only [Pi.mul_apply]
    rw [sPath_zero,show (1/12:ℝ)*(1/12+1/4)=(1/6)^2 by norm_num,
      Real.sqrt_sq_eq_abs,abs_of_nonneg (by norm_num)]
    norm_num

theorem gaudin_sqrt_zero:Real.sqrt (gaudinRatio 0)=2/Real.sqrt 3:=by
  rw [gaudin_ratio_zero,Real.sqrt_div (by norm_num)]
  norm_num

theorem gaudin_sqrt_jet:HasDerivAt (fun x=>Real.sqrt (gaudinRatio x)) 0 0:=by
  convert actual_ratio_jet.sqrt (by rw [gaudin_ratio_zero];norm_num) using 1
  simp

def reducedCoefficient(k:ℕ)(x:ℝ):ℝ:=
  kinematicRoot x*boundarySum k x*Real.sqrt (gaudinRatio x)

theorem reducedCoefficient_zero(k:ℕ):reducedCoefficient k 0=
    (k:ℝ)*((k:ℝ)^2-1)/(12*Real.sqrt 3):=by
  unfold reducedCoefficient
  rw [kinetic_zero,boundarySum_zero,gaudin_sqrt_zero]
  ring

theorem reducedCoefficient_jet(k:ℕ):
    HasDerivWithinAt (reducedCoefficient k) (10*reducedCoefficient k 0) (Ici 0) 0:=by
  have A:HasDerivWithinAt kinematicRoot (5/3) (Ici 0) 0:=kinetic_jet.hasDerivWithinAt
  have B:=boundarySum_jet k
  have C:HasDerivWithinAt (fun x=>Real.sqrt (gaudinRatio x)) 0 (Ici 0) 0:=
    gaudin_sqrt_jet.hasDerivWithinAt
  convert (A.mul B).mul C using 1
  · rfl
  · rw [reducedCoefficient,kinetic_zero]
    ring

/-- The actual independent Feynman/MPS normalized jet has exactly
the same value and first coefficient as this rational auxiliary transfer
with the source Eq.(16) first-order flux. The quantum rational +10
was not inserted as a source coefficient. -/
theorem agreement_with_normalizedJet(k:ℕ)(x:ℝ)(v:Fin 6→ℝ)
    (C:DefectKonishi.cyclic v)(Q:∀i,DefectKonishi.raising v i=0)(P:0<v 0):
    DefectKonishi.normalizedJet k x v=
      (reducedCoefficient k 0:ℂ)*(1+(x:ℂ)*(10+12*
        (Complex.digamma (DefectKonishi.realA (k:ℝ))+
          (Real.eulerMascheroniConstant:ℂ)-(Real.log 2:ℂ)))):=by
  rw [DefectKonishi.actual_normalizedJet k x v C Q P,reducedCoefficient_zero]
  unfold DefectKonishi.treeCoefficient
  push_cast
  ring

#print axioms reducedCoefficient_zero
#print axioms reducedCoefficient_jet
#print axioms agreement_with_normalizedJet
end AdS5CFT4.Perturbative.DefectTransfer
