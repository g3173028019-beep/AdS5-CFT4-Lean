import AdS5CFT4.Localization.CuspLaurentOrthogonal
/-! Actual leading and final Laurent coefficients of the QSC
determinant, and norm Eq.(5.21). The remaining Toeplitz determinants
are the literal minors, not independent fitted normalization
constants. All finite charge L; assume the required denominator
is nonzero at the chosen parameters. -/
noncomputable section
open Complex Matrix Finset MeasureTheory
namespace AdS5CFT4.Localization.CuspLaurent
open SchurGas

def Mtilde(n:ℕ)(g a:ℝ):ℂ:=(Matrix.of (fun i j:Fin n↦bessel g a ((i.val:ℤ)-j.val))).det
lemma cofactor_row(n:ℕ)(I:ℤ→ℂ)(j:Fin (n+1)):
    rowDet n I (unitRow n j)=(-1:ℂ)^((n:ℕ)+j.val)*
      ((toeplitz (n+1) I).submatrix (Fin.last n).succAbove j.succAbove).det:=by
  change ((toeplitz (n+1) I).updateRow (Fin.last n) (unitRow n j)).det=_
  rw [det_succ_row _ (Fin.last n),sum_eq_single j]
  · have H:((toeplitz (n+1) I).updateRow (Fin.last n) (unitRow n j)).submatrix (Fin.last n).succAbove j.succAbove=
        (toeplitz (n+1) I).submatrix (Fin.last n).succAbove j.succAbove:=by
      ext i k
      simp only [submatrix_apply,Fin.succAbove_last]
      rw [updateRow_ne]
      exact Fin.castSucc_ne_last i
    rw [H]
    have E:((toeplitz (n+1) I).updateRow (Fin.last n) (unitRow n j)) (Fin.last n) j=1:=by simp [unitRow]
    rw [E,mul_one,Fin.val_last]
  · intro i _ H
    rw [updateRow_self]
    simp [unitRow,H]
  · simp
theorem monic_coefficient(L:ℕ)(g a:ℝ):coefficient L g a (Fin.last (2*L))=M (2*L) g a:=by
  unfold coefficient M
  rw [cofactor_row]
  simp only [Fin.val_last,Fin.succAbove_last]
  have E:(toeplitz (2*L+1) (bessel g a)).submatrix Fin.castSucc Fin.castSucc=toeplitz (2*L) (bessel g a):=by ext i j;rfl
  rw [E,show 2*L+2*L=2*(L+L) by omega,pow_mul]
  norm_num
theorem low_coefficient(L:ℕ)(g a:ℝ):coefficient L g a 0=Mtilde (2*L) g a:=by
  unfold coefficient Mtilde
  rw [cofactor_row]
  simp only [Fin.val_zero,add_zero,Fin.succAbove_last,Fin.succAbove_zero]
  have E:(toeplitz (2*L+1) (bessel g a)).submatrix Fin.castSucc Fin.succ=
      Matrix.of (fun i j:Fin (2*L)↦bessel g a ((i.val:ℤ)-j.val)):=by
    ext i j
    simp only [submatrix_apply,toeplitz,Fin.val_castSucc,Fin.val_succ,of_apply]
    congr 1
    omega
  rw [E,pow_mul]
  norm_num
theorem normalized_norm{g:ℝ}(G:g≠0)(a:ℝ)(L:ℕ):
    (∫u,density g a u*P L g a u*P L g a u ∂circle)=
      Mtilde (2*L) g a*M (2*L+1) g a/((factor g)*(M (2*L) g a)^2):=by
  have E(u:ℝ):density g a u*P L g a u*P L g a u=
      (density g a u*rawP L g a u*rawP L g a u)/(M (2*L) g a)^2:=by
    unfold P
    simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_pow,pow_two]
    ring
  simp_rw [E]
  rw [integral_div,raw_norm G,low_coefficient]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring
theorem normalized_orthog{g:ℝ}(G:g≠0)(a:ℝ)(L J:ℕ)(B:J<L):
    (∫u,density g a u*P L g a u*P J g a u ∂circle)=0:=by
  have E(u:ℝ):density g a u*P L g a u*P J g a u=
      (density g a u*rawP L g a u*rawP J g a u)/(M (2*L) g a*M (2*J) g a):=by
    unfold P
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  simp_rw [E]
  rw [integral_div,raw_inner G a L J B,zero_div]
#print axioms monic_coefficient
#print axioms normalized_norm
#print axioms normalized_orthog
end AdS5CFT4.Localization.CuspLaurent
