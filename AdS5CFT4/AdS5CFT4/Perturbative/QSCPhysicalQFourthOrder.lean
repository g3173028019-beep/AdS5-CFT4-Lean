import AdS5CFT4.Perturbative.QSCPhysicalQTransport

/-! Four independent physical Q_i obey a common fourth-order
scalar Baxter relation on a genuine determinant chart, rather
than four separately guessed equations. The five rows below
are exact P-dependent transported projections of the *same*
four-dimensional physical Q_{a|i} initial data. Their signed
minors give the common coefficients by an actual 5x5
determinant with duplicate column. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

def readRow(p r:ℂ→Vec4)(u:ℂ)(n:ℕ):Vec4:=
  - (r (rising u n) ᵥ*forwardChain p r u n)

theorem actual_projection(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:ActualQQ p r q)
    (R:∀v,r v⬝ᵥp v=0)(u:ℂ)(n:ℕ):
    physicalQ r q (rising u n)=readRow p r u n ᵥ* lower q u:=by
  rw [physicalQ_lower_read p r q H R,forward_propagation p r q H R]
  unfold readRow
  rw [neg_vecMul,vecMul_vecMul]

abbrev Rect:=Matrix (Fin 5) (Fin 4) ℂ

def fiveRows(p r:ℂ→Vec4)(u:ℂ):Rect:=fun n a=>readRow p r u n.val a
def omitRow(W:Rect)(j:Fin 5):Mat4:=W.submatrix j.succAbove id
def bcoeff(W:Rect)(j:Fin 5):ℂ:=(-1:ℂ)^j.val*det (omitRow W j)
def twiceCol(W:Rect)(a:Fin 4):Matrix (Fin 5) (Fin 5) ℂ:=
  fun j b=>Fin.cases (W j a) (W j) b

theorem repeated_det(W:Rect)(a:Fin 4):det (twiceCol W a)=0:=by
  apply det_zero_of_column_eq (i:=0) (j:=a.succ)
  · exact (Fin.succ_ne_zero a).symm
  · intro j
    simp [twiceCol]

theorem bcoeff_annihilates(W:Rect)(a:Fin 4):∑j:Fin 5,bcoeff W j*W j a=0:=by
  have E:=repeated_det W a
  rw [det_succ_column_zero] at E
  have H:∀j:Fin 5,(twiceCol W a).submatrix j.succAbove Fin.succ=omitRow W j:=by
    intro j
    ext i b
    simp [twiceCol,omitRow]
  simpa only [bcoeff,twiceCol,Fin.cases_zero,H,mul_assoc,mul_comm,mul_left_comm] using E

theorem actual_fourth_order(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:ActualQQ p r q)
    (R:∀v,r v⬝ᵥp v=0)(u:ℂ)(i:Fin 4):
    ∑j:Fin 5,bcoeff (fiveRows p r u) j*physicalQ r q (rising u j.val) i=0:=by
  have E:∀j:Fin 5,physicalQ r q (rising u j.val) i=∑a:Fin 4,(fiveRows p r u) j a*lower q u a i:=by
    intro j
    rw [actual_projection p r q H R]
    rfl
  simp_rw [E,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  simp_rw [←mul_assoc]
  rw [←Finset.sum_mul,bcoeff_annihilates,zero_mul]

theorem nonsingular_forward_read(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:ActualQQ p r q)
    (R:∀v,r v⬝ᵥp v=0)(u:ℂ)(M:det (omitRow (fiveRows p r u) 4)≠0)(i:Fin 4):
    physicalQ r q (rising u 4) i=
      -(∑j:Fin 4,bcoeff (fiveRows p r u) j.castSucc*
        physicalQ r q (rising u j.val) i)/det (omitRow (fiveRows p r u) 4):=by
  have E:=actual_fourth_order p r q H R u i
  rw [Fin.sum_univ_castSucc] at E
  change (∑j:Fin 4,bcoeff (fiveRows p r u) j.castSucc*
    physicalQ r q (rising u j.val) i)+bcoeff (fiveRows p r u) 4*
    physicalQ r q (rising u 4) i=0 at E
  have A:bcoeff (fiveRows p r u) 4=det (omitRow (fiveRows p r u) 4):=by norm_num [bcoeff]
  rw [A] at E
  apply (eq_div_iff M).2
  linear_combination E

#print axioms actual_projection
#print axioms actual_fourth_order
#print axioms nonsingular_forward_read
end AdS5CFT4.Perturbative.QSC.MixedQ
