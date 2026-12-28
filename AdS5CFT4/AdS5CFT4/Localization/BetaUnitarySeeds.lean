import AdS5CFT4.Localization.BetaUniformShift
import AdS5CFT4.Localization.BetaMomentMetric
/-! Actual D-flat normal seeds for every selected primitive-order
minimal-rank invertible F-flat pair and third field. In the derived
uniform cyclic basis, clock and permutation matrices are unitary,
the third field is a scalar times their true reversed adjoints.
Therefore all three ordinary D-flat commutators vanish in that
coordinate basis. The basis need not initially be unitary; the
separate moment-map uniqueness calculation addresses that. -/
open Matrix Complex Module
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.BetaMatrix
open BetaOrbit BetaTraceSelection BetaMoment
def twoSidedUnitary{d:ℕ}(A:MatC d):Prop:=A*Aᴴ=1 ∧ Aᴴ*A=1
lemma primitive_norm{d:ℕ}{q:ℂ}(D:0<d)(Q:IsPrimitiveRoot q d):‖q‖=1:=by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg q) D.ne').mp
  rw [←norm_pow,Q.pow_eq_one,norm_one]
lemma scalar_unit{z:ℂ}(Z:‖z‖=1):z*conj z=1:=by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Z,one_pow,Complex.ofReal_one]
lemma clock_seed_unitary(n:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1)):
    twoSidedUnitary (clockSeed n q):=by
  have F(i:Fin (n+1)):q^i.val*conj (q^i.val)=1:=by
    apply scalar_unit
    rw [norm_pow,primitive_norm (by omega:n+1>0) Q,one_pow]
  constructor
  · unfold clockSeed
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases E:i=j
    · subst j
      simpa [Complex.star_def] using F i
    · simp [Matrix.diagonal_apply,Matrix.one_apply,E]
  · unfold clockSeed
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases E:i=j
    · subst j
      simpa [Complex.star_def,mul_comm] using F i
    · simp [Matrix.diagonal_apply,Matrix.one_apply,E]
lemma shift_seed_unitary(n:ℕ):twoSidedUnitary (shiftSeed n):=by
  unfold shiftSeed twoSidedUnitary
  constructor <;>rw [Matrix.conjTranspose_permMatrix,←Matrix.permMatrix_mul] <;>simp
lemma unit_adjoint{d:ℕ}{A:MatC d}(H:twoSidedUnitary A):twoSidedUnitary Aᴴ:=by
  unfold twoSidedUnitary at *
  simpa using H.symm
lemma unit_product{d:ℕ}{A B:MatC d}(HA:twoSidedUnitary A)(HB:twoSidedUnitary B):
    twoSidedUnitary (A*B):=by
  constructor
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc A B,←Matrix.mul_assoc B Bᴴ Aᴴ,HB.1,one_mul,HA.1]
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc Bᴴ Aᴴ,←Matrix.mul_assoc Aᴴ A B,HA.2,one_mul,HB.2]
lemma normal_scaled{d:ℕ}{A:MatC d}(H:twoSidedUnitary A)(z:ℂ):
    (z • A)*(z • A)ᴴ=(z • A)ᴴ*(z • A):=by
  rw [Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,H.1,H.2,mul_comm z]
theorem actual_dflat_seed(n:ℕ)(X Y Z XI YI:MatC (n+1)){q:ℂ}
    (Q:IsPrimitiveRoot q (n+1))(XY:X*Y=q •(Y*X))(YZ:Y*Z=q •(Z*Y))(ZX:Z*X=q •(X*Z))
    (XL:XI*X=1)(YL:YI*Y=1):
    ∃l r t:ℂ,∃B:Basis (Fin (n+1)) ℂ (V (n+1)),l≠0 ∧ r≠0 ∧
      (act _ X).toMatrix B B=l • clockSeed n q ∧
      (act _ Y).toMatrix B B=r • shiftSeed n ∧
      (act _ Z).toMatrix B B=(t/(l*r)) • ((shiftSeed n)ᴴ*(clockSeed n q)ᴴ) ∧
      BetaMoment.normalMoment (![ (act _ X).toMatrix B B,(act _ Y).toMatrix B B,
        (act _ Z).toMatrix B B] : Fin 3→MatC (n+1))=0:=by
  obtain ⟨l,r,B,L0,R0,DX,DY⟩:=actual_seed_matrices n (act _ X) (act _ Y) Q (action_relation XY)
    (act_injective X XI XL) (act_injective Y YI YL)
  obtain ⟨t,T⟩:=scalar_XYZ n X Y Z XI YI Q XY YZ ZX XL YL
  let M:MatC (n+1) ≃ₐ[ℂ] MatC (n+1):=(act (n+1)).trans (LinearMap.toMatrixAlgEquiv B)
  have TH:M X*M Y*M Z=t • (1:MatC (n+1)):=by simpa only [map_mul,map_smul,map_one] using congrArg M T
  change (act _ X).toMatrix B B*(act _ Y).toMatrix B B*(act _ Z).toMatrix B B=t • (1:MatC (n+1)) at TH
  rw [DX,DY] at TH
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul] at TH
  rw [mul_comm r l] at TH
  have E:(clockSeed n q*shiftSeed n)*(act _ Z).toMatrix B B=(t/(l*r)) • (1:MatC (n+1)):=by
    apply BetaCentral.scalar_cancel (mul_ne_zero L0 R0)
    rw [TH,smul_smul]
    congr 1
    field_simp
  have CU:=clock_seed_unitary n Q
  have SU:=shift_seed_unitary n
  have DZ:(act _ Z).toMatrix B B=(t/(l*r)) • ((shiftSeed n)ᴴ*(clockSeed n q)ᴴ):=by
    calc
      _=((shiftSeed n)ᴴ*(clockSeed n q)ᴴ)*
          ((clockSeed n q*shiftSeed n)*(act _ Z).toMatrix B B):=by
        rw [←Matrix.mul_assoc,Matrix.mul_assoc (shiftSeed n)ᴴ (clockSeed n q)ᴴ,
          ←Matrix.mul_assoc (clockSeed n q)ᴴ (clockSeed n q),CU.2,one_mul,SU.2,one_mul]
      _=_:=by rw [E,Matrix.mul_smul,mul_one]
  refine ⟨l,r,t,B,L0,R0,DX,DY,DZ,?_⟩
  rw [DX,DY,DZ]
  unfold BetaMoment.normalMoment
  simp only [Fin.sum_univ_three]
  let A:=l • clockSeed n q
  let K:=r • shiftSeed n
  let D:=(t/(l*r)) • ((shiftSeed n)ᴴ*(clockSeed n q)ᴴ)
  change (A*Aᴴ-Aᴴ*A)+(K*Kᴴ-Kᴴ*K)+(D*Dᴴ-Dᴴ*D)=0
  dsimp only [A,K,D]
  rw [sub_eq_zero.mpr (normal_scaled CU l),sub_eq_zero.mpr (normal_scaled SU r),
    sub_eq_zero.mpr (normal_scaled (unit_product (unit_adjoint SU) (unit_adjoint CU)) (t/(l*r)))]
  simp
#print axioms actual_dflat_seed
end AdS5CFT4.Localization.BetaMatrix
