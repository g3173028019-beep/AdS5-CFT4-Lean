import AdS5CFT4.Localization.FermiSpectrum

/-! # Transport between the orbital spectrum and measured eigenvalues
Take the orthogonal eigenwaves of P exp(tX) P. In the Gaussian measure
each squared wave has unit mass and the prescribed compressed eigenvalue
as mean. The sum of its conditional variances equals the *measured*
unnormalized connected Wilson two-point function. -/
open Real Set Finset MeasureTheory Matrix
open scoped Topology BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.FermiSpectrum
open WilsonMultiplicative ExteriorWilson DoubleWilson HermiteKernel

theorem herm_zero (N : ℕ) : herm N 0=1 := by
  ext i j
  simp only [herm,hermiteGram_zero_source,Matrix.one_apply]
  by_cases h : i=j
  · subst j;rw [if_pos rfl,if_pos rfl,←d_sq i];field_simp [(d_pos _).ne']
  · simp [h,Fin.val_ne_of_ne h]

theorem mass_one (N : ℕ) (t : ℝ) (j : Fin N) :
    Integrable (fun x ↦ rotate N t j x^2) stdGaussian ∧ (∫ x,rotate N t j x^2 ∂stdGaussian)=1 := by
  simpa only [zero_mul,exp_zero,mul_one,herm_zero,Matrix.mul_one,left_unit,Matrix.one_apply_eq] using
    rotated_source N t 0 j

theorem actual_mean (N : ℕ) (t : ℝ) (j : Fin N) :
    (∫ x,rotate N t j x^2*exp (t*x) ∂stdGaussian)=eig N t j := by
  rw [(rotated_source N t t j).2,eigenbasis,Matrix.diagonal_apply_eq]

theorem eig_nonneg (N : ℕ) (t : ℝ) (j : Fin N) : 0≤eig N t j := by
  rw [←actual_mean]
  positivity

theorem trace_conjugate (N : ℕ) (t : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    ((U N t)ᵀ*A*U N t).trace=A.trace := by
  rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,right_unit,Matrix.one_mul]

theorem occupied_trace (N : ℕ) (s : ℝ) : (herm N s).trace=(occupied N s).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,herm,occupied_apply,←sq,d_sq]

theorem sum_moments (N : ℕ) (t s : ℝ) :
    (∑ j,∫ x,rotate N t j x^2*exp (s*x) ∂stdGaussian)=(occupied N s).trace := by
  simp only [(rotated_source ..).2]
  change ((U N t)ᵀ*herm N s*U N t).trace=_
  rw [trace_conjugate,occupied_trace]

private theorem squared_transfer (N : ℕ) (t : ℝ) :
    (herm N t*herm N t).trace=(occupied N t*occupied N t).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,herm,occupied_apply]
  apply sum_congr rfl;intro j _;apply sum_congr rfl;intro i _
  rw [←d_sq i,←d_sq j]
  ring

theorem sum_squares (N : ℕ) (t : ℝ) :
    (∑ j,eig N t j^2)=(occupied N t*occupied N t).trace := by
  have q : (U N t)ᵀ*(herm N t*herm N t)*U N t=
      Matrix.diagonal (eig N t)*Matrix.diagonal (eig N t) := by
    calc
      _=(U N t)ᵀ*herm N t*(herm N t*U N t) := by simp only [Matrix.mul_assoc]
      _=(U N t)ᵀ*herm N t*(U N t*Matrix.diagonal (eig N t)) := by rw [diagonalize]
      _=((U N t)ᵀ*herm N t*U N t)*Matrix.diagonal (eig N t) := by simp only [Matrix.mul_assoc]
      _=_ := by rw [eigenbasis]
  have h := congrArg Matrix.trace q
  rw [trace_conjugate,squared_transfer] at h
  simpa [Matrix.diagonal_mul_diagonal,pow_two] using h.symm

def cost (N : ℕ) (t : ℝ) (j : Fin N) := ∫ x,rotate N t j x^2*(exp (t*x)-eig N t j)^2 ∂stdGaussian

theorem cost_split (N : ℕ) (t : ℝ) (j : Fin N) : cost N t j=
    (∫ x,rotate N t j x^2*exp (2*t*x) ∂stdGaussian)-(eig N t j)^2 := by
  have e (x : ℝ) : rotate N t j x^2*(exp (t*x)-eig N t j)^2=
      (rotate N t j x^2*exp (2*t*x) - (rotate N t j x^2*exp (t*x))*(2*eig N t j))+
        rotate N t j x^2*(eig N t j)^2 := by
    rw [show exp (2*t*x)=exp (t*x)^2 by rw [←exp_natCast_mul];push_cast;ring_nf]
    ring
  have a := (rotated_source N t (2*t) j).1
  have b := ((rotated_source N t t j).1).mul_const (2*eig N t j)
  have c := ((mass_one N t j).1).mul_const (eig N t j^2)
  have i : Integrable (fun x ↦ rotate N t j x^2*exp (2*t*x)-(rotate N t j x^2*exp (t*x))*(2*eig N t j))
      stdGaussian := a.sub b
  simp only [cost,e]
  rw [integral_add i c,integral_sub a b,integral_mul_const,integral_mul_const,actual_mean,(mass_one N t j).2]
  ring

theorem sum_cost {N : ℕ} (hN : 0<N) (t : ℝ) :
    (∑ j,cost N t j)=connected N t t := by
  simp only [cost_split,Finset.sum_sub_distrib,sum_moments,sum_squares,connected_exact hN,←two_mul]

#print axioms sum_cost
end AdS5CFT4.Localization.FermiSpectrum
