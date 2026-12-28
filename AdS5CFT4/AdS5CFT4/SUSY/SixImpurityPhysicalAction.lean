import AdS5CFT4.SUSY.SixImpurityCommutatorBasis
import AdS5CFT4.SUSY.SU2TwoLoopPhysicalHermitian
/-! The source input is precisely the published original
BKS Eq.(4.5/6) action on the THREE ACTUAL commutator
polynomials in Eq.(4.4), with its normalization. This input
does NOT postulate their eigenvalues or an orthogonal trace
metric. The preceding literal basis read transports it to the
independent measured trace-polynomial domain. -/
noncomputable section
namespace AdS5CFT4.SUSY.SixImpurity
open Matrix MvPolynomial
open SL2Finite (Poly)
open SU2TwoLoop

def BKSRead (N:ℕ):Prop:=
  ∀v:Fin 3→ℂ,
    D2 0 1 (sourceState N v)=sourceState N ((source2 (N:ℂ)).transpose*ᵥ v) ∧
    D4 (sourceState N v)=sourceState N ((source4 (N:ℂ)).transpose*ᵥ v)

lemma basisChange_surjective (v:Fin 3→ℂ):∃u:Fin 3→ℂ,basisChange*ᵥ u=v:=by
  refine ⟨![-v 0,-(v 0+v 1)/2,-v 2/2],?_⟩
  funext i
  fin_cases i <;>simp [basisChange,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;>ring

theorem physical_action2 {N:ℕ}(H:BKSRead N)(v:Fin 3→ℂ):
    D2 0 1 (actualState N v)=actualState N (D2Mat (N:ℂ)*ᵥ v):=by
  obtain ⟨u,rfl⟩:=basisChange_surjective v
  have T:=(H u).1
  rw [source_state_read,source_state_read,Matrix.mulVec_mulVec,←source_basis2,←Matrix.mulVec_mulVec] at T
  exact T

theorem physical_action4 {N:ℕ}(H:BKSRead N)(v:Fin 3→ℂ):
    D4 (actualState N v)=actualState N (D4Mat (N:ℂ)*ᵥ v):=by
  obtain ⟨u,rfl⟩:=basisChange_surjective v
  have T:=(H u).2
  rw [source_state_read,source_state_read,Matrix.mulVec_mulVec,←source_basis4,←Matrix.mulVec_mulVec] at T
  exact T

lemma actualState_add (N:ℕ)(v w:Fin 3→ℂ):
    actualState N (v+w)=actualState N v+actualState N w:=by
  unfold actualState AdS5CFT4.Perturbative.SixMix.state
  simp only [Pi.add_apply,map_add,map_mul]
  ring
lemma actualState_smul (N:ℕ)(z:ℂ)(v:Fin 3→ℂ):
    actualState N (z • v)=z • actualState N v:=by
  unfold actualState AdS5CFT4.Perturbative.SixMix.state
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_add,suEval_C,MvPolynomial.smul_eq_C_mul]
  ring

def scaled2 {N:ℕ}(F:Poly 2 N):Poly 2 N:= ((4*(N:ℂ))⁻¹) • D2 0 1 F
def scaled4 {N:ℕ}(F:Poly 2 N):Poly 2 N:= ((4*(N:ℂ)^2)⁻¹) • D4 F
def physicalPencil {N:ℕ}(t:ℂ)(F:Poly 2 N):Poly 2 N:=scaled2 F+t • scaled4 F

theorem physical_pencil_read {N:ℕ}(H:BKSRead N)(t:ℂ)(v:Fin 3→ℂ):
    physicalPencil t (actualState N v)=actualState N (pencil (N:ℂ) t *ᵥ v):=by
  unfold physicalPencil scaled2 scaled4 pencil
  rw [physical_action2 H,physical_action4 H,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    actualState_add,actualState_smul,actualState_smul]
  rw [smul_smul]
  simp [div_eq_mul_inv]

open AdS5CFT4.Protected.Gaussian (inner)
open AdS5CFT4.Perturbative.BargmannTransport
open SL2Finite (bra_smul ket_smul)

lemma D2_Hermitian_all {N:ℕ}(P Q:Poly 2 N):inner (D2 0 1 P) Q=inner P (D2 0 1 Q):=by
  have E(F:Poly 2 N):D2 0 1 F=(-2:ℂ) • U2 0 1 F:=by
    simp only [D2,MvPolynomial.smul_eq_C_mul,map_neg,map_ofNat]
  rw [E,E,bra_smul,ket_smul,U2_Hermitian]
  simp only [map_neg,map_ofNat]
theorem scaled2_Hermitian {N:ℕ}(P Q:Poly 2 N):
    inner (scaled2 P) Q=inner P (scaled2 Q):=by
  rw [scaled2,scaled2,bra_smul,ket_smul,D2_Hermitian_all]
  simp only [map_mul,map_inv₀,map_natCast,map_ofNat]
theorem scaled4_Hermitian {N:ℕ}(P Q:Poly 2 N):
    inner (scaled4 P) Q=inner P (scaled4 Q):=by
  rw [scaled4,scaled4,bra_smul,ket_smul,D4_Hermitian]
  simp only [map_mul,map_inv₀,map_natCast,map_ofNat,map_pow]

#print axioms physical_action4
#print axioms physical_pencil_read
#print axioms scaled4_Hermitian
end AdS5CFT4.SUSY.SixImpurity
