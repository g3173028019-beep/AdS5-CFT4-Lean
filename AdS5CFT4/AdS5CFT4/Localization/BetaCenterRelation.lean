import AdS5CFT4.Localization.BetaMatrixNormalForm
/-! The central hypersurface relation is derived from literal cyclic
F-flat matrix words. No ansatz for a commutative coordinate variety.
The phase from moving noncommuting colors is retained in the
coordinate definition. Minimal-rank normal form identifies all four
central matrix values as actual scalar matrices. -/
open Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.BetaMatrix
open BetaTraceSelection
def triangle(n:ℕ):ℕ:=∑k∈range n,k
@[simp] lemma triangle_zero:triangle 0=0:=by simp [triangle]
lemma triangle_succ(n:ℕ):triangle (n+1)=triangle n+n:=by simp [triangle,sum_range_succ]
lemma YZ_move_X{d:ℕ}{X Y Z:Col d}{q:ℂ}
    (XY:X*Y=q •(Y*X))(ZX:Z*X=q •(X*Z))(n:ℕ):
    (Y*Z)*X^n=X^n*(Y*Z):=by
  rw [Matrix.mul_assoc,move_right ZX,Matrix.mul_smul,←Matrix.mul_assoc Y (X^n) Z,
    ←Matrix.smul_mul,←move_left XY,Matrix.mul_assoc]
lemma triple_power_step{d:ℕ}{X Y Z:Col d}{q:ℂ}
    (XY:X*Y=q •(Y*X))(YZ:Y*Z=q •(Z*Y))(ZX:Z*X=q •(X*Z))(n:ℕ):
    X^(n+1)*Y^(n+1)*Z^(n+1)=q^n •((X*Y*Z)*(X^n*Y^n*Z^n)):=by
  symm
  calc
    _=q^n • (X*((Y*Z)*X^n)*Y^n*Z^n):=by simp only [Matrix.mul_assoc]
    _=q^n • (X*(X^n*(Y*Z))*Y^n*Z^n):=by rw [YZ_move_X XY ZX]
    _=(X*X^n*Y)*(q^n • (Z*Y^n))*Z^n:=by
      simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
    _=(X*X^n*Y)*(Y^n*Z)*Z^n:=by rw [←move_left YZ]
    _=_:=by
      rw [pow_succ' X,pow_succ' Y,pow_succ' Z]
      simp only [Matrix.mul_assoc]
theorem actual_power_relation{d:ℕ}{X Y Z:Col d}{q:ℂ}
    (XY:X*Y=q •(Y*X))(YZ:Y*Z=q •(Z*Y))(ZX:Z*X=q •(X*Z))(n:ℕ):
    X^n*Y^n*Z^n=q^triangle n • (X*Y*Z)^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [triple_power_step XY YZ ZX,ih,Matrix.mul_smul,smul_smul,←pow_succ',triangle_succ,pow_add,
      mul_comm (q^n)]
    rw [pow_add]
lemma scalar_matrix_faithful(n:ℕ){a b:ℂ}
    (H:a • (1:Col (n+1))=b • (1:Col (n+1))):a=b:=by
  have E:=congrFun (congrFun H 0) 0
  simpa using E
/-- The exact scalar relation between the four coordinates of the
actual selected invertible-minimal-rank rational branch. -/
theorem actual_center_hypersurface(n:ℕ)(X Y Z XI YI:Col (n+1)){q:ℂ}
    (Q:IsPrimitiveRoot q (n+1))(XY:X*Y=q •(Y*X))(YZ:Y*Z=q •(Z*Y))(ZX:Z*X=q •(X*Z))
    (XL:XI*X=1)(YL:YI*Y=1):
    ∃u v w t:ℂ,X^(n+1)=u • (1:Col (n+1)) ∧ Y^(n+1)=v • (1:Col (n+1)) ∧
      Z^(n+1)=w • (1:Col (n+1)) ∧ X*Y*Z=t • (1:Col (n+1)) ∧
      u*v*w=q^triangle (n+1)*t^(n+1):=by
  obtain ⟨u,v,w,t,U,V,W,T⟩:=scalar_four_coordinates n X Y Z XI YI Q XY YZ ZX XL YL
  refine ⟨u,v,w,t,U,V,W,T,scalar_matrix_faithful n ?_⟩
  have R:=actual_power_relation XY YZ ZX (n+1)
  rw [U,V,W,T] at R
  simpa [Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_pow,mul_comm,mul_assoc,mul_left_comm] using R
#print axioms actual_power_relation
#print axioms actual_center_hypersurface
end AdS5CFT4.Localization.BetaMatrix
