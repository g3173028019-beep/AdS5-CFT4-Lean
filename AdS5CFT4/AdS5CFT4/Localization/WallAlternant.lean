import Mathlib
/-! # Exact bordered determinant reduction
Reconstructed common algebra, for a matrix with first column 1.
The simultaneous differences of lower rows and the first row arise
from multiplication by a determinant-one matrix, not formal row lore. -/
open Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.WallAlternant
abbrev M(n:ℕ):=Matrix (Fin n) (Fin n) ℂ
def lower(n:ℕ):M (n+1):=Matrix.of (fun i j ↦Fin.cases (if i=0 then 1 else -1) (fun k ↦if i=k.succ then 1 else 0) j)
theorem lower_entry₀ {n:ℕ}(i:Fin (n+1)):lower n i 0=if i=0 then 1 else -1:=rfl
theorem lower_entry_succ {n:ℕ}(i:Fin (n+1))(j:Fin n):lower n i j.succ=if i=j.succ then 1 else 0:=rfl
theorem lower_det (n:ℕ):(lower n).det=1:=by
  rw [det_succ_row_zero,Fin.sum_univ_succ];simp [lower_entry₀,lower_entry_succ]
  have X:(lower n).submatrix Fin.succ Fin.succ=(1:M n):=by ext i j;simp [lower_entry_succ,Matrix.one_apply,Fin.succ_inj]
  rw [X];simp [Ne.symm (Fin.succ_ne_zero _)]
theorem product₀ {n:ℕ}(A:M (n+1))(j:Fin (n+1)):
    (lower n*A) 0 j=A 0 j:=by
  rw [Matrix.mul_apply,Fin.sum_univ_succ];simp [lower_entry₀,lower_entry_succ,Ne.symm (Fin.succ_ne_zero _)]
theorem product_succ {n:ℕ}(A:M (n+1))(i:Fin n)(j:Fin (n+1)):
    (lower n*A) i.succ j=A i.succ j-A 0 j:=by
  rw [Matrix.mul_apply,Fin.sum_univ_succ];simp [lower_entry₀,lower_entry_succ,Fin.succ_inj];ring
theorem border {n:ℕ}(A:M (n+1))(H:∀i,A i 0=1):
    A.det=(Matrix.of (fun i j:Fin n ↦A i.succ j.succ-A 0 j.succ)).det:=by
  have X:(lower n*A).det=A.det:=by rw [det_mul,lower_det,one_mul]
  rw [←X,det_succ_column_zero,Fin.sum_univ_succ]
  simp only [product₀,product_succ,H,sub_self,mul_zero,zero_mul,sum_const_zero,add_zero,pow_zero,one_mul]
  simp;congr 1;ext i j;exact product_succ A i j.succ
#print axioms border
end AdS5CFT4.Localization.WallAlternant
