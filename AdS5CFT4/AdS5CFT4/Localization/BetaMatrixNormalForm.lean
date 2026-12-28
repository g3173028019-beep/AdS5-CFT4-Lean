import AdS5CFT4.Localization.BetaCentralMonomials
import AdS5CFT4.Localization.BetaOrbitWrap
/-! Bind the rational-beta minimal-rank normal form to the original
complex color matrix multiplication and mulVec action. At primitive
order equal to rank, every selected invertible XY pair has a true
cyclic basis; the actual F-flat third matrix is then determined by
the scalar XYZ and the indicated original two-sided inverses. -/
open Matrix Module LinearMap Function
noncomputable section
namespace AdS5CFT4.Localization.BetaMatrix
open BetaTraceSelection BetaOrbit
abbrev act(d:ℕ):Col d ≃ₐ[ℂ] E d:=Matrix.toLinAlgEquiv'
lemma act_injective{d:ℕ}(X XI:Col d)(L:XI*X=1):Injective (act d X):=by
  intro x y H
  have A:=congrArg (act d XI) H
  change ((act d XI)*(act d X)) x=((act d XI)*(act d X)) y at A
  rw [←map_mul,L,map_one] at A
  exact A
lemma action_relation{d:ℕ}{X Y:Col d}{q:ℂ}(H:X*Y=q •(Y*X)):
    act d X*act d Y=q •(act d Y*act d X):=by
  simpa only [map_mul,map_smul] using congrArg (act d) H
lemma action_commute{d:ℕ}{X Y:Col d}(H:Commute X Y):Commute (act d X) (act d Y):=by
  change act d X*act d Y=act d Y*act d X
  simpa only [map_mul] using congrArg (act d) H.eq
theorem actual_matrix_wrap(n:ℕ)(X Y XI YI:Col (n+1)){q:ℂ}
    (Q:IsPrimitiveRoot q (n+1))(H:X*Y=q •(Y*X))(XL:XI*X=1)(YL:YI*Y=1):
    ∃l s:ℂ,∃B:Basis (Fin (n+1)) ℂ (V (n+1)),
      l≠0 ∧ s≠0 ∧ (∀i,X *ᵥ B i=(l*q^i.val) • B i) ∧
      (∀i:Fin n,Y *ᵥ B i.castSucc=B i.succ) ∧ Y *ᵥ B (Fin.last n)=s • B 0:=
  exists_wrap_basis n (act _ X) (act _ Y) Q (action_relation H) (act_injective X XI XL) (act_injective Y YI YL)
theorem actual_commutant(n:ℕ)(X Y A XI YI:Col (n+1)){q:ℂ}
    (Q:IsPrimitiveRoot q (n+1))(H:X*Y=q •(Y*X))(XL:XI*X=1)(YL:YI*Y=1)
    (AX:Commute A X)(AY:Commute A Y):
    ∃s:ℂ,A=s • (1:Col (n+1)):=by
  obtain ⟨s,E⟩:=scalar_joint_commutant n (act _ X) (act _ Y) (act _ A)
    Q (action_relation H) (act_injective X XI XL) (act_injective Y YI YL)
    (action_commute AX) (action_commute AY)
  refine ⟨s,(act (n+1)).injective ?_⟩
  simpa only [map_smul,map_one] using E
lemma scalar_XYZ(n:ℕ)(X Y Z XI YI:Col (n+1)){q:ℂ}
    (Q:IsPrimitiveRoot q (n+1))(XY:X*Y=q •(Y*X))(YZ:Y*Z=q •(Z*Y))(ZX:Z*X=q •(X*Z))
    (XL:XI*X=1)(YL:YI*Y=1):∃t:ℂ,X*Y*Z=t • (1:Col (n+1)):=by
  have C:Commute X (X*Y*Z) ∧ Commute Y (X*Y*Z) ∧ Commute Z (X*Y*Z):=by
    simpa [word] using BetaCentral.central_word X Y Z (Q.ne_zero (by omega)) XY YZ ZX 1 1 1 rfl rfl
  exact actual_commutant n X Y (X*Y*Z) XI YI Q XY XL YL C.1.symm C.2.1.symm
/-- Every third scalar matrix on this actual minimal primitive F-flat
branch is fixed by the scalar central XYZ and original inverse pair. -/
theorem actual_third_scalar(n:ℕ)(X Y Z XI YI:Col (n+1)){q:ℂ}
    (Q:IsPrimitiveRoot q (n+1))(XY:X*Y=q •(Y*X))(YZ:Y*Z=q •(Z*Y))(ZX:Z*X=q •(X*Z))
    (XL:XI*X=1)(YL:YI*Y=1):
    ∃t:ℂ,X*Y*Z=t • (1:Col (n+1)) ∧ Z=t • (YI*XI):=by
  obtain ⟨t,T⟩:=scalar_XYZ n X Y Z XI YI Q XY YZ ZX XL YL
  refine ⟨t,T,?_⟩
  calc
    Z=(YI*XI)*(X*Y*Z):=by
      rw [←Matrix.mul_assoc (YI*XI) (X*Y) Z,
        ←Matrix.mul_assoc (YI*XI) X Y,Matrix.mul_assoc YI XI X,XL,mul_one,YL,one_mul]
    _=_:=by rw [T,Matrix.mul_smul,mul_one]
theorem scalar_four_coordinates(n:ℕ)(X Y Z XI YI:Col (n+1)){q:ℂ}
    (Q:IsPrimitiveRoot q (n+1))(XY:X*Y=q •(Y*X))(YZ:Y*Z=q •(Z*Y))(ZX:Z*X=q •(X*Z))
    (XL:XI*X=1)(YL:YI*Y=1):
    ∃u v w t:ℂ,X^(n+1)=u • (1:Col (n+1)) ∧ Y^(n+1)=v • (1:Col (n+1)) ∧
      Z^(n+1)=w • (1:Col (n+1)) ∧ X*Y*Z=t • (1:Col (n+1)):=by
  have C:=BetaCentral.central_coordinates X Y Z (Q.ne_zero (by omega)) Q.pow_eq_one XY YZ ZX
  have A:=C (X^(n+1)) (by simp)
  have B:=C (Y^(n+1)) (by simp)
  have F:=C (Z^(n+1)) (by simp)
  obtain ⟨u,U⟩:=actual_commutant n X Y (X^(n+1)) XI YI Q XY XL YL A.1.symm A.2.1.symm
  obtain ⟨v,V⟩:=actual_commutant n X Y (Y^(n+1)) XI YI Q XY XL YL B.1.symm B.2.1.symm
  obtain ⟨w,W⟩:=actual_commutant n X Y (Z^(n+1)) XI YI Q XY XL YL F.1.symm F.2.1.symm
  obtain ⟨t,T⟩:=scalar_XYZ n X Y Z XI YI Q XY YZ ZX XL YL
  exact ⟨u,v,w,t,U,V,W,T⟩
#print axioms actual_matrix_wrap
#print axioms actual_third_scalar
#print axioms scalar_four_coordinates
end AdS5CFT4.Localization.BetaMatrix
