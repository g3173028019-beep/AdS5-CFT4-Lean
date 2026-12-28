import AdS5CFT4.Localization.BetaUnitarySeeds
import AdS5CFT4.Localization.BetaMomentSimilarity
import AdS5CFT4.Localization.BetaCenterRelation
/-! The actual complex similarity of two D-flat minimal-rank
primitive-beta triples is unitary up to a scalar. First use the
literal positive Gram commutation theorem, then the actual scalar
joint commutant of the primitive F-flat pair. The scalar Gram is
real positive and its square root rescales the original similarity,
not an asserted existence from an abstract quotient theorem. -/
open Matrix Complex Module
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace AdS5CFT4.Localization.BetaMatrix
open BetaMoment
lemma gram_scalar_real(n:ℕ)(S SI:MatC (n+1))(R:S*SI=1)(L:SI*S=1){c:ℂ}
    (H:Sᴴ*S=c • (1:MatC (n+1))):∃ρ:ℝ,0<ρ ∧ c=(ρ:ℂ):=by
  have P:=true_gram_positive S SI R L
  have E:=P.1.eq
  rw [H,Matrix.conjTranspose_smul,Matrix.conjTranspose_one] at E
  have C:star c=c:=scalar_matrix_faithful n E
  have J:=congrArg Complex.im C
  have Z:c.im=0:=by simp [Complex.star_def] at J;linarith
  have CC:c=(c.re:ℂ):=by apply Complex.ext <;> simp [Z]
  let v:Fin (n+1)→ℂ:=Pi.single 0 1
  have V0:v≠0:=by
    intro F
    have A:=congrFun F 0
    simp [v] at A
  have A:=P.re_dotProduct_pos V0
  rw [H,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul] at A
  have B:(star v) ⬝ᵥ v=1:=by
    have E:star v=v:=by
      funext i
      by_cases H:i=0 <;>simp [v,H]
    rw [E]
    unfold v
    rw [single_dotProduct]
    simp
  rw [B,smul_eq_mul,mul_one] at A
  exact ⟨c.re,A,CC⟩
lemma scalar_gram_unitary(n:ℕ)(S SI:MatC (n+1))(R:S*SI=1)(L:SI*S=1){ρ:ℝ}
    (P:0<ρ)(G:Sᴴ*S=(ρ:ℂ) • (1:MatC (n+1))):
    ∃U:MatC (n+1),twoSidedUnitary U ∧ ∀A:MatC (n+1),sim S SI A=U*A*Uᴴ:=by
  let r:=Real.sqrt ρ
  have r0:0<r:=Real.sqrt_pos.2 P
  have RR:r^2=ρ:=Real.sq_sqrt P.le
  have R0:(r:ℂ)≠0:=by exact_mod_cast r0.ne'
  let U:MatC (n+1):=((r:ℂ)⁻¹) • S
  have E:Sᴴ=(ρ:ℂ) • SI:=by
    calc
      _=(Sᴴ*S)*SI:=by rw [Matrix.mul_assoc,R,mul_one]
      _=_:=by rw [G,Matrix.smul_mul,one_mul]
  have UH:Uᴴ=(r:ℂ) • SI:=by
    unfold U
    rw [Matrix.conjTranspose_smul,E,smul_smul]
    have C:star ((r:ℂ)⁻¹)*(ρ:ℂ)=(r:ℂ):=by
      simp [Complex.star_def]
      rw [←RR]
      push_cast
      field_simp [R0]
    rw [C]
  have UL:Uᴴ*U=1:=by
    rw [UH]
    unfold U
    rw [Matrix.smul_mul,Matrix.mul_smul,L,smul_smul,mul_comm,inv_mul_cancel₀ R0,one_smul]
  have UR:U*Uᴴ=1:=mul_eq_one_comm.mp UL
  refine ⟨U,⟨UR,UL⟩,?_⟩
  intro A
  rw [UH]
  unfold U sim
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ R0,one_smul]
/-- Actual selected primitive pair irreducibility makes any complex
similarity between two D-flat triples a scalar times a unitary. -/
theorem primitive_unitary_similarity(n:ℕ)(S SI X Y Z XI YI:MatC (n+1)){q:ℂ}
    (R:S*SI=1)(L:SI*S=1)(Q:IsPrimitiveRoot q (n+1))
    (XY:X*Y=q •(Y*X))(XL:XI*X=1)(YL:YI*Y=1)
    (D0:normalMoment (![X,Y,Z]:Fin 3→MatC (n+1))=0)
    (D1:normalMoment (fun i:Fin 3↦sim S SI ((![X,Y,Z]:Fin 3→MatC (n+1)) i))=0):
    ∃U:MatC (n+1),twoSidedUnitary U ∧ ∀A:MatC (n+1),sim S SI A=U*A*Uᴴ:=by
  have AX:Commute (Sᴴ*S) X:=actual_similarity_commutes S SI R L _ D0 D1 0
  have AY:Commute (Sᴴ*S) Y:=actual_similarity_commutes S SI R L _ D0 D1 1
  obtain ⟨c,C⟩:=actual_commutant n X Y (Sᴴ*S) XI YI Q XY XL YL AX AY
  obtain ⟨ρ,P,E⟩:=gram_scalar_real n S SI R L C
  rw [E] at C
  exact scalar_gram_unitary n S SI R L P C
#print axioms gram_scalar_real
#print axioms primitive_unitary_similarity
end AdS5CFT4.Localization.BetaMatrix
