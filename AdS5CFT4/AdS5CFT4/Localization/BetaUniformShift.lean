import AdS5CFT4.Localization.BetaMatrixNormalForm
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.LinearAlgebra.Matrix.Permutation
/-! Rescale the actual cyclic basis by nonzero root of its wrap
coefficient. This makes the shift uniform on all links, including
the final wrap. The resulting standard-coordinate matrices are
a scalar clock and a scalar permutation shift. This is derived for
every selected primitive-rank pair, not imposed as a gauge ansatz. -/
open Module Matrix
noncomputable section
namespace AdS5CFT4.Localization.BetaOrbit
lemma root_nonzero{d:ℕ}{r s:ℂ}(D:0<d)(R:r^d=s)(S:s≠0):r≠0:=by
  intro H
  apply S
  rw [←R,H,zero_pow D.ne']
lemma cyclic_rescale(n:ℕ)(X Y:E (n+1))(B:Basis (Fin (n+1)) ℂ (V (n+1)))(l q s r:ℂ)
    (R:r^(n+1)=s)(R0:r≠0)
    (D:∀i,X (B i)=(l*q^i.val) • B i)
    (Ystep:∀i:Fin n,Y (B i.castSucc)=B i.succ)(Ylast:Y (B (Fin.last n))=s • B 0):
    ∃C:Basis (Fin (n+1)) ℂ (V (n+1)),
      (∀i,X (C i)=(l*q^i.val) • C i) ∧
      (∀i,Y (C i)=r • C (finRotate (n+1) i)):=by
  let w:Fin (n+1)→ℂ:=fun i↦(r⁻¹)^i.val
  have U:∀i,IsUnit (w i):=fun i↦isUnit_iff_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero R0))
  let C:=B.isUnitSMul U
  have F(i:Fin (n+1)):C i=(r⁻¹)^i.val • B i:=B.isUnitSMul_apply U i
  refine ⟨C,?_,?_⟩
  · intro i
    rw [F,map_smul,D,smul_smul,smul_smul,mul_comm]
  · intro j
    refine Fin.lastCases ?_ (fun i:Fin n↦?_) j
    · rw [F,finRotate_last,F,Fin.val_last,Fin.val_zero,pow_zero,one_smul,map_smul,Ylast,smul_smul]
      rw [←R,pow_succ,←mul_assoc,←mul_pow,inv_mul_cancel₀ R0,one_pow,one_mul]
    · have J:finRotate (n+1) i.castSucc=i.succ:=finRotate_of_lt i.isLt
      rw [J,F,F,Fin.val_castSucc,Fin.val_succ,map_smul,Ystep,smul_smul,pow_succ]
      rw [show r*(r⁻¹^i.val*r⁻¹)=(r⁻¹)^i.val from by
        rw [mul_left_comm, mul_inv_cancel₀ R0,mul_one]]
theorem uniform_orbit_basis(n:ℕ)(X Y:E (n+1)){q:ℂ}
    (Q:IsPrimitiveRoot q (n+1))(H:X*Y=q •(Y*X))(XI:Function.Injective X)(YI:Function.Injective Y):
    ∃l r:ℂ,∃C:Basis (Fin (n+1)) ℂ (V (n+1)),
      l≠0 ∧ r≠0 ∧ (∀i,X (C i)=(l*q^i.val) • C i) ∧
      (∀i,Y (C i)=r • C (finRotate (n+1) i)):=by
  obtain ⟨l,s,B,L0,S0,D,Ystep,Ylast⟩:=exists_wrap_basis n X Y Q H XI YI
  obtain ⟨r,R⟩:=IsAlgClosed.exists_pow_nat_eq s (by omega:0<n+1)
  have R0:=root_nonzero (by omega:0<n+1) R S0
  obtain ⟨C,DX,DY⟩:=cyclic_rescale n X Y B l q s r R R0 D Ystep Ylast
  exact ⟨l,r,C,L0,R0,DX,DY⟩
def clockSeed(n:ℕ)(q:ℂ):Matrix (Fin (n+1)) (Fin (n+1)) ℂ:=
  Matrix.diagonal (fun i↦q^i.val)
def shiftSeed(n:ℕ):Matrix (Fin (n+1)) (Fin (n+1)) ℂ:=
  Equiv.Perm.permMatrix ℂ ((finRotate (n+1))⁻¹)
lemma shift_seed_apply(n:ℕ)(i j:Fin (n+1)):
    shiftSeed n i j=if i=finRotate (n+1) j then 1 else 0:=by
  unfold shiftSeed Equiv.Perm.permMatrix PEquiv.toMatrix
  simp [eq_comm]
  have E:i=j+1↔j=i-1:=by
    constructor
    · intro H;rw [H,add_sub_cancel_right]
    · intro H;rw [H,sub_add_cancel]
  by_cases P:i=j+1
  · rw [if_pos P,if_pos (E.mp P)]
  · have Q:¬j=i-1:=fun H↦P (E.mpr H)
    rw [if_neg P,if_neg Q]
theorem actual_seed_matrices(n:ℕ)(X Y:E (n+1)){q:ℂ}
    (Q:IsPrimitiveRoot q (n+1))(H:X*Y=q •(Y*X))(XI:Function.Injective X)(YI:Function.Injective Y):
    ∃l r:ℂ,∃C:Basis (Fin (n+1)) ℂ (V (n+1)),
      l≠0 ∧ r≠0 ∧ X.toMatrix C C=l • clockSeed n q ∧ Y.toMatrix C C=r • shiftSeed n:=by
  obtain ⟨l,r,C,L0,R0,DX,DY⟩:=uniform_orbit_basis n X Y Q H XI YI
  refine ⟨l,r,C,L0,R0,?_,?_⟩
  · rw [diagonal_matrix X C l q DX]
    ext i j
    by_cases E:i=j <;>simp [clockSeed,Matrix.diagonal_apply,Matrix.smul_apply,E,smul_eq_mul]
  · ext i j
    rw [LinearMap.toMatrix_apply,DY,Matrix.smul_apply,shift_seed_apply,map_smul,Finsupp.smul_apply,C.repr_self,Finsupp.single_apply]

#print axioms uniform_orbit_basis
#print axioms actual_seed_matrices
end AdS5CFT4.Localization.BetaOrbit
