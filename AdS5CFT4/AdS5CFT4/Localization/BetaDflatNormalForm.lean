import AdS5CFT4.Localization.BetaUnitaryGauge
import Mathlib.LinearAlgebra.Matrix.Basis
/-! The selected minimal-rank primitive beta F-flat and D-flat triple
is unitarily equivalent to the actual scalar clock, scalar cyclic
shift, and scalar reversed-adjoint product. This final bridge uses
the concrete change-of-basis matrix of the derived orbit basis,
the actual D-flat normal representative there, and the independent
positive-Gram uniqueness argument. No complete orbit-space quotient
or all noninvertible/trace-projected branches are claimed. -/
open Matrix Module
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.BetaMatrix
open BetaOrbit BetaMoment
def basisChange{d:ℕ}(B:Basis (Fin d) ℂ (V d)):MatC d:=
  (Pi.basisFun ℂ (Fin d)).toMatrix B
def basisChangeInv{d:ℕ}(B:Basis (Fin d) ℂ (V d)):MatC d:=
  B.toMatrix (Pi.basisFun ℂ (Fin d))
lemma basisChange_right{d:ℕ}(B:Basis (Fin d) ℂ (V d)):
    basisChange B*basisChangeInv B=1:=
  Basis.toMatrix_mul_toMatrix_flip _ _
lemma basisChange_left{d:ℕ}(B:Basis (Fin d) ℂ (V d)):
    basisChangeInv B*basisChange B=1:=
  Basis.toMatrix_mul_toMatrix_flip _ _
def coordinates{d:ℕ}(B:Basis (Fin d) ℂ (V d)):MatC d ≃ₐ[ℂ] MatC d:=
  (act d).trans (LinearMap.toMatrixAlgEquiv B)
lemma actual_basis_similarity{d:ℕ}(B:Basis (Fin d) ℂ (V d))(A:MatC d):
    sim (basisChange B) (basisChangeInv B) (coordinates B A)=A:=by
  unfold sim basisChange basisChangeInv coordinates
  change (Pi.basisFun ℂ (Fin d)).toMatrix B*(act d A).toMatrix B B*
    B.toMatrix (Pi.basisFun ℂ (Fin d))=A
  rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix,LinearMap.toMatrix_eq_toMatrix']
  exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' A
theorem actual_dflat_unitary_normal_form(n:ℕ)(X Y Z XI YI:MatC (n+1)){q:ℂ}
    (Q:IsPrimitiveRoot q (n+1))(XY:X*Y=q •(Y*X))(YZ:Y*Z=q •(Z*Y))(ZX:Z*X=q •(X*Z))
    (XL:XI*X=1)(YL:YI*Y=1)
    (D:normalMoment (![X,Y,Z]:Fin 3→MatC (n+1))=0):
    ∃l r t:ℂ,∃U:MatC (n+1),l≠0 ∧ r≠0 ∧ twoSidedUnitary U ∧
      X=U*(l • clockSeed n q)*Uᴴ ∧ Y=U*(r • shiftSeed n)*Uᴴ ∧
      Z=U*((t/(l*r)) • ((shiftSeed n)ᴴ*(clockSeed n q)ᴴ))*Uᴴ:=by
  obtain ⟨l,r,t,B,L0,R0,DX,DY,DZ,D0⟩:=actual_dflat_seed n X Y Z XI YI Q XY YZ ZX XL YL
  let M:=coordinates B
  let S:=basisChange B
  let SI:=basisChangeInv B
  have E:M X*M Y=q •(M Y*M X):=by
    simpa only [map_mul,map_smul] using congrArg M XY
  have EL:M XI*M X=1:=by rw [←map_mul,XL,map_one]
  have FL:M YI*M Y=1:=by rw [←map_mul,YL,map_one]
  have H0:normalMoment (![M X,M Y,M Z]:Fin 3→MatC (n+1))=0:=D0
  have H1:(fun i:Fin 3↦sim S SI ((![M X,M Y,M Z]:Fin 3→MatC (n+1)) i))=
      (![X,Y,Z]:Fin 3→MatC (n+1)):=by
    funext i
    fin_cases i
    · exact actual_basis_similarity B X
    · exact actual_basis_similarity B Y
    · exact actual_basis_similarity B Z
  have H2:normalMoment (fun i:Fin 3↦sim S SI ((![M X,M Y,M Z]:Fin 3→MatC (n+1)) i))=0:=by rw [H1,D]
  obtain ⟨U,U0,J⟩:=primitive_unitary_similarity n S SI (M X) (M Y) (M Z) (M XI) (M YI)
    (basisChange_right B) (basisChange_left B) Q E EL FL H0 H2
  refine ⟨l,r,t,U,L0,R0,U0,?_,?_,?_⟩
  · have F:= (actual_basis_similarity B X).symm.trans (J (M X))
    change X=U*(act _ X).toMatrix B B*Uᴴ at F
    rwa [DX] at F
  · have F:= (actual_basis_similarity B Y).symm.trans (J (M Y))
    change Y=U*(act _ Y).toMatrix B B*Uᴴ at F
    rwa [DY] at F
  · have F:= (actual_basis_similarity B Z).symm.trans (J (M Z))
    change Z=U*(act _ Z).toMatrix B B*Uᴴ at F
    rwa [DZ] at F
#print axioms actual_dflat_unitary_normal_form
end AdS5CFT4.Localization.BetaMatrix
