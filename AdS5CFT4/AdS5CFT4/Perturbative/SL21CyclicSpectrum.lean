import AdS5CFT4.Perturbative.SL21DescendantProjection

/-! Actual length-two cyclic scalar-fermion trace projection.
It keeps the 0 and 3 eigenchannels of a single oriented bond;
the two cyclic bonds then give 0 and 6. The two eigenvectors
with eigenvalue 2 fail this graded trace projection. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HarmonicCut.SL21
open Complex

def twoBond(v:Fin 4→ℂ):Fin 4→ℂ:=
  coeffMatrix.mulVec v+cyclicCoefficient (coeffMatrix.mulVec (cyclicCoefficient v))

theorem cyclic_two_dimensional(v:Fin 4→ℂ)(H:cyclicCoefficient v=v):
    v=((v 0+2*v 1)/3) • vProtected+((v 0-v 1)/3) • vPrimary3:=by
  have E0:=congrArg (fun a:Fin 4→ℂ=>a 0) H
  have E1:=congrArg (fun a:Fin 4→ℂ=>a 1) H
  norm_num [cyclicCoefficient] at E0 E1
  funext i
  fin_cases i <;>norm_num [vProtected,vPrimary3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  · ring
  · ring
  · linear_combination -E1
  · linear_combination -E0

theorem protected_twoBond:twoBond vProtected=0:=by
  rw [twoBond,cyclic_eigenvectors.1,vector_spectrum.1]
  funext i
  simp [cyclicCoefficient]

theorem unprotected_twoBond:twoBond vPrimary3=(6:ℂ) • vPrimary3:=by
  rw [twoBond,cyclic_eigenvectors.2.1,vector_spectrum.2.2.2]
  funext i
  fin_cases i <;>norm_num [vPrimary3,cyclicCoefficient,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem cyclic_full_spectrum(v:Fin 4→ℂ)(H:cyclicCoefficient v=v):
    ∃ a b:ℂ,v=a • vProtected+b • vPrimary3:=⟨_,_,cyclic_two_dimensional v H⟩

#print axioms cyclic_full_spectrum
#print axioms protected_twoBond
#print axioms unprotected_twoBond
end AdS5CFT4.Perturbative.HarmonicCut.SL21
