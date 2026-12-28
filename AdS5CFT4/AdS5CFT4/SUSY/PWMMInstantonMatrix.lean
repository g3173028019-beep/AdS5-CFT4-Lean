import AdS5CFT4.SUSY.PWMMMagnetic
/-! Actual non-proportional SU(3) three-matrix ansatz in the
original right-invariant PWMM curvature. The literal
matrix equation gives the open-chain Toda first-order system. -/
noncomputable section
namespace AdS5CFT4.SUSY.PWMM.Instanton
open Matrix Finset AdS5CFT4.Gauge
open scoped BigOperators Matrix

def triplet (x y z₁ z₂ z₃:ℂ):XYZ 3 :=
  ![!![0,x/2,0;x/2,0,y/2;0,y/2,0],
    !![0,-Complex.I*x/2,0;Complex.I*x/2,0,-Complex.I*y/2;0,Complex.I*y/2,0],
    !![z₁,0,0;0,z₂,0;0,0,z₃]]

def flow (x y z₁ z₂ z₃:ℂ):XYZ 3 :=
  triplet (x*(1-z₁+z₂)) (y*(1-z₂+z₃)) (z₁-x^2/2) (z₂+(x^2-y^2)/2) (z₃+y^2/2)

theorem true_toda_matrix (x y z₁ z₂ z₃:ℂ) (i:Fin 3):
    flow x y z₁ z₂ z₃ i=triplet x y z₁ z₂ z₃ i+
      Complex.I • bracket (triplet x y z₁ z₂ z₃ (cyc₁ i)) (triplet x y z₁ z₂ z₃ (cyc₂ i)) := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [flow,triplet,cyc₁,cyc₂,bracket,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal_apply] <;>
    (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> norm_num <;> ring

theorem physical_magnetic_toda (R:ℝ) (x y z₁ z₂ z₃:ℂ) (i:Fin 3):
    magnetic R (fun j=>-(α R) • triplet x y z₁ z₂ z₃ j) i=
      (-(α R)^2) • flow x y z₁ z₂ z₃ i := by
  rw [magnetic_read,true_toda_matrix]
  simp only [bracket,smul_mul_smul,←smul_sub,smul_smul,smul_add]
  module

theorem triplet_hermitian (x y z₁ z₂ z₃:ℝ) (i:Fin 3):
    (triplet x y z₁ z₂ z₃ i)ᴴ=triplet x y z₁ z₂ z₃ i := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;> simp [triplet]

theorem trace_metric (x y z₁ z₂ z₃:ℂ):
    ∑i:Fin 3,trSq (triplet x y z₁ z₂ z₃ i)=x^2+y^2+z₁^2+z₂^2+z₃^2 := by
  simp [triplet,trSq,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal_apply]
  all_goals try ring_nf
  all_goals norm_num [Complex.I_sq] <;> ring

theorem cubic_metric (x y z₁ z₂ z₃:ℂ):
    Complex.I*((triplet x y z₁ z₂ z₃ 0)*
      bracket (triplet x y z₁ z₂ z₃ 1) (triplet x y z₁ z₂ z₃ 2)).trace =
      -(x^2*(z₁-z₂)+y^2*(z₂-z₃))/2 := by
  simp [triplet,bracket,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal_apply]
  all_goals try ring_nf
  all_goals norm_num [Complex.I_sq] <;> ring

#print axioms true_toda_matrix
#print axioms physical_magnetic_toda
#print axioms triplet_hermitian
#print axioms trace_metric
#print axioms cubic_metric
end AdS5CFT4.SUSY.PWMM.Instanton
