import AdS5CFT4.Localization.WallPhysicalClear
/-! Plancherel on the actual measured class-function Gram. -/
noncomputable section
open Complex MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate
namespace AdS5CFT4.Localization.WallObservable
open WallCartan WallHyper WallGlue

theorem measured_wall_norm{n:ℕ}(f:𝓢(C n,ℂ))(F:Alt f):
    (∫x:C n,‖rad x*S (classFn f) x‖^2)/(n.factorial:ℝ)=
      (∫x:C n,‖rad x*classFn f x‖^2)/(n.factorial:ℝ):=by
  simp_rw [wall_clear _ F,class_clear _ F]
  unfold WallGlue.lift
  simp only [SchwartzMap.smul_apply,norm_smul,norm_inv,norm_pow,Complex.norm_I,one_pow,inv_one,one_mul]
  rw [SchwartzMap.integral_norm_sq_fourierInv]

#print axioms measured_wall_norm
end AdS5CFT4.Localization.WallObservable
