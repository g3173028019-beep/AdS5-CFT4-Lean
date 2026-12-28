import AdS5CFT4.Perturbative.QSCKonishiLeftRightSource

/-! Actual SL(2) left-right symplectic form from the
same P^a=chi P source. The physical rank-one update
preserves chi exactly. Hence Q^T chi Q is genuinely
periodic along every regular upper orbit, not an
independent postulated Q normalization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

abbrev physicalChi:Mat4:=AdS5CFT4.Perturbative.QSC.chi

theorem chi_transpose_exact:physicalChiᵀ= -physicalChi:=by
  ext a b
  fin_cases a <;>fin_cases b <;>norm_num [physicalChi,AdS5CFT4.Perturbative.QSC.chi]

theorem chi_square_exact:physicalChi*physicalChi= -1:=by
  ext a b
  fin_cases a <;>fin_cases b <;>norm_num [physicalChi,AdS5CFT4.Perturbative.QSC.chi,Matrix.mul_apply,Fin.sum_univ_four]

theorem actual_symplectic_transfer(p:Vec4):
    (U p (chiAction p))ᵀ*physicalChi*U p (chiAction p)=physicalChi:=by
  ext a b
  fin_cases a <;>fin_cases b <;>
    simp [U,chiAction,physicalChi,AdS5CFT4.Perturbative.QSC.chi,Matrix.mul_apply,Matrix.transpose_apply,Function.swap,Fin.sum_univ_four,vecMulVec_apply] <;>ring

theorem symplectic_conjugate(U Q:Mat4)(H:Uᵀ*physicalChi*U=physicalChi):
    (U*Q)ᵀ*physicalChi*(U*Q)=Qᵀ*physicalChi*Q:=by
  calc
    _=Qᵀ*(Uᵀ*physicalChi*U)*Q:=by rw [transpose_mul];noncomm_ring
    _=_:=by rw [H]

theorem actual_symplectic_orbit(Q:ℂ→Mat4)(P:ℂ→Vec4)(z:ℂ)
    (T:∀n,Q (rising z n)=U (P (rising z n+I/2)) (chiAction (P (rising z n+I/2)))*Q (rising z (n+1)))(n:ℕ):
    (Q (rising z n))ᵀ*physicalChi*Q (rising z n)=(Q z)ᵀ*physicalChi*Q z:=by
  induction n with
  | zero => simp [rising_zero]
  | succ n ih =>
    rw [T n,symplectic_conjugate _ _ (actual_symplectic_transfer _)] at ih
    exact ih

#print axioms chi_square_exact
#print axioms actual_symplectic_transfer
#print axioms actual_symplectic_orbit
end AdS5CFT4.Perturbative.QSC.MixedQ
