import AdS5CFT4.Localization.CuspLaurentNorm
/-! Elementary but actual finite determinant uniqueness for
the QSC last-row polynomial: if coefficient c has leading
component one and annihilates the first n original Toeplitz
rows, replace the last column of the determinant by the
linear combination with coefficients c. The first n entries
then vanish and the determinant is exactly m_n times the
Laurent readout. This is the finite matrix proof, not a
postulated uniqueness of the localization Gram. -/
noncomputable section
open Complex Matrix Finset
namespace AdS5CFT4.Localization.CuspLaurent

theorem determinant_interpolation(n:ℕ)(I:ℤ→ℂ)(c v:Fin (n+1)→ℂ)
    (C:c (Fin.last n)=1)
    (R:∀i:Fin n, ∑j:Fin (n+1),c j*I ((i.val:ℤ)+1-j.val)=0):
    rowDet n I v=(toeplitz n I).det*(∑j:Fin (n+1),c j*v j):=by
  let A:Matrix (Fin (n+1)) (Fin (n+1)) ℂ:=(toeplitz (n+1) I).updateRow (Fin.last n) v
  let B:=A.updateCol (Fin.last n) (fun i↦∑j,c j*A i j)
  have E:B.det=A.det:=by
    unfold B
    rw [show (fun i:Fin (n+1)↦∑j,c j*A i j)=(fun i↦∑j,c j•A i j) by rfl,
      det_updateCol_sum,C,one_smul]
  have T (i:Fin n):B i.castSucc (Fin.last n)=0:=by
    unfold B
    rw [updateCol_self]
    unfold A
    simp_rw [updateRow_ne (Fin.castSucc_ne_last i)]
    exact R i
  have J:B (Fin.last n) (Fin.last n)=∑j:Fin (n+1),c j*v j:=by
    unfold B
    rw [updateCol_self]
    unfold A
    simp
  have D:B.submatrix (Fin.last n).succAbove (Fin.last n).succAbove=toeplitz n I:=by
    ext i j
    simp only [submatrix_apply,Fin.succAbove_last]
    unfold B A
    rw [updateCol_ne (Fin.castSucc_ne_last j),updateRow_ne (Fin.castSucc_ne_last i)]
    rfl
  change A.det=_
  rw [←E,det_succ_column B (Fin.last n),sum_eq_single (Fin.last n)]
  · rw [J,D,Fin.val_last,show n+n=2*n by omega,pow_mul]
    norm_num
    ring
  · intro i _ N
    have H: i.val<n:=by have K:=i.isLt;have E':i.val≠n:=fun h↦N (Fin.ext h);omega
    let j:Fin n:=⟨i.val,H⟩
    have E':j.castSucc=i:=Fin.ext rfl
    rw [←E',T,mul_zero,zero_mul]
  · simp
#print axioms determinant_interpolation
end AdS5CFT4.Localization.CuspLaurent
