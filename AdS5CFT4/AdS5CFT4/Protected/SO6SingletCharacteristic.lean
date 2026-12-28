import AdS5CFT4.Protected.SO6SingletCompleteRows
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Determinant of the exact four-state one-loop source block, in
the physical normalization D₂/(2N), basis (A,B,C,E). The determinant
is independently expanded; BKS Eq.(1.12) is a comparison, not input. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix
open scoped Matrix
def rowMatrix(N:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
 !![18*N,-4*N,14,-4;-4*N,8*N,4,-24;24,-24,24*N,0;20,-20,4*N,0]
def normalRows(e:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
 !![9,-2,7*e,-2*e;-2,4,2*e,-12*e;12*e,-12*e,12,0;10*e,-10*e,2,0]
theorem physical_normalization(N:ℝ)(H:N≠0):
 (2*N)•normalRows N⁻¹=rowMatrix N:=by
 ext i j
 fin_cases i <;>fin_cases j <;>simp [rowMatrix,normalRows] <;>field_simp [H] <;>ring

def characteristic(u x:ℝ):ℝ:=
 x^4-25*x^3+(188-160*u)*x^2-(384-1760*u)*x-7680*u

theorem actual_characteristic(e x:ℝ):
 (x•(1:Matrix (Fin 4) (Fin 4) ℝ)-normalRows e).det=characteristic (e^2) x:=by
 have H:x•(1:Matrix (Fin 4) (Fin 4) ℝ)-normalRows e=
   !![x-9,2,-7*e,2*e;2,x-4,-2*e,12*e;-12*e,12*e,x-12,0;-10*e,10*e,-2,x]:=by
   ext i j
   fin_cases i <;>fin_cases j <;>simp [normalRows] <;>ring
 rw [H,Matrix.det_succ_row_zero,Fin.sum_univ_four]
 simp [Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ,characteristic]
 ring

theorem planar_polynomial(x:ℝ):
 characteristic 0 x=x*(x-12)*(x^2-13*x+32):=by unfold characteristic;ring

#print axioms physical_normalization
#print axioms actual_characteristic
end AdS5CFT4.Protected.SixSinglet
