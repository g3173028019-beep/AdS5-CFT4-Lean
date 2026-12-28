import AdS5CFT4.SUSY.ThermalSourceEuclideanTomography
/-! Concrete limitation of thermal source reconstruction from only two-
and three-point data: a four-state chordless cycle with an undetected
Wilson-loop phase. Even a simple nonresonant energy packet cannot recover
the missing cycle phase without a nonzero anchor or higher correlation. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalSourceTomography.Cycle
open Matrix Complex BigOperators
open scoped ComplexConjugate

def Eint:Fin 4→ℤ:=![0,1,4,10]
def E(i:Fin 4):ℝ:=Eint i

theorem simple_int:Function.Injective Eint:=by decide
theorem nonresonant_int:∀i j k l:Fin 4,i≠j→Eint j-Eint i=Eint l-Eint k→i=k∧j=l:=by decide

theorem actual_simple:Function.Injective E:=by
  intro i j H
  apply simple_int
  unfold E at H
  exact_mod_cast H

theorem actual_nonresonant(i j k l:Fin 4)(N:i≠j)(H:E j-E i=E l-E k):i=k∧j=l:=by
  apply nonresonant_int i j k l N
  unfold E at H
  exact_mod_cast H

def A:Matrix (Fin 4) (Fin 4) ℂ:=!![0,1,0,1;1,0,1,0;0,1,0,1;1,0,1,0]
def B:Matrix (Fin 4) (Fin 4) ℂ:=!![0,1,0,-1;1,0,1,0;0,1,0,1;-1,0,1,0]

theorem actual_hermitian:A.IsHermitian∧B.IsHermitian:=by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [A,B,Matrix.conjTranspose_apply]

theorem actual_pair_same(i j:Fin 4):‖A i j‖^2=‖B i j‖^2:=by
  fin_cases i <;> fin_cases j <;> norm_num [A,B]

theorem actual_triangle_A(i j k:Fin 4):A i j*A j k*A k i=0:=by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [A]

theorem actual_triangle_B(i j k:Fin 4):B i j*B j k*B k i=0:=by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [B]

theorem actual_2pt_same(w:Fin 4→Fin 4→ℂ):
    (∑i,∑j,w i j*(‖A i j‖^2:ℝ))=∑i,∑j,w i j*(‖B i j‖^2:ℝ):=by
  simp_rw [actual_pair_same]

theorem actual_3pt_same(w:Fin 4→Fin 4→Fin 4→ℂ):
    (∑i,∑j,∑k,w i j k*(A i j*A j k*A k i))=
      ∑i,∑j,∑k,w i j k*(B i j*B j k*B k i):=by
  simp [actual_triangle_A,actual_triangle_B]

lemma actual_cycle_product_A:A 0 1*A 1 2*A 2 3*A 3 0=1:=by norm_num [A]
lemma actual_cycle_product_B:B 0 1*B 1 2*B 2 3*B 3 0=(-1:ℂ):=by norm_num [B]

theorem actual_no_diagonal_phase:
    ¬∃u:Fin 4→ℂ,(∀i,‖u i‖=1)∧∀i j,B i j=conj (u i)*A i j*u j:=by
  rintro ⟨u,U,G⟩
  have V(i:Fin 4):conj (u i)*u i=1:=by
    rw [mul_comm,Complex.mul_conj',U]
    norm_num
  have H:B 0 1*B 1 2*B 2 3*B 3 0=A 0 1*A 1 2*A 2 3*A 3 0:=by
    rw [G,G,G,G]
    calc
      _=(conj (u 0)*u 0)*(conj (u 1)*u 1)*(conj (u 2)*u 2)*(conj (u 3)*u 3)*
        (A 0 1*A 1 2*A 2 3*A 3 0):=by ring
      _=_:=by simp [V]
  rw [actual_cycle_product_A,actual_cycle_product_B] at H
  norm_num at H

#print axioms actual_nonresonant
#print axioms actual_2pt_same
#print axioms actual_3pt_same
#print axioms actual_no_diagonal_phase
end AdS5CFT4.SUSY.ThermalSourceTomography.Cycle
