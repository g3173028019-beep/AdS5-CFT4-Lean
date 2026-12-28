import AdS5CFT4.Protected.FtermAmbientVectorCodec
import Mathlib.Analysis.Matrix.Spectrum
noncomputable section
namespace AdS5CFT4.Protected.FtermBound
open Finset MvPolynomial Matrix
open AdS5CFT4.Perturbative.HolomorphicFterm
open scoped Classical
variable {F ι:Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]
def ambientEigenvalues(l:ℕ):AmbientLabel F ι l→ℝ:=(actual_ambient_Hermitian (F:=F) (ι:=ι) l).eigenvalues
theorem actual_complete_factorization(l:ℕ):
 (ambientIntMatrix (F:=F) (ι:=ι) l).charpoly.map (Int.castRingHom ℂ)=∏i:AmbientLabel F ι l,(Polynomial.X-Polynomial.C (ambientEigenvalues l i:ℂ)):=by
 calc
  _=((ambientIntMatrix (F:=F) (ι:=ι) l).map (Int.castRingHom ℂ)).charpoly:=(Matrix.charpoly_map _ _).symm
  _=(symMat (F:=F) (ι:=ι) l).charpoly:=(actual_similarity_charpoly (F:=F) (ι:=ι) l).symm
  _=_:=(actual_ambient_Hermitian (F:=F) (ι:=ι) l).charpoly_eq
theorem actual_complete_eigenpacket(l:ℕ)(i:AmbientLabel F ι l):
 ∃P:Poly F ι,P.IsHomogeneous l∧P≠0∧H P=C (ambientEigenvalues l i:ℂ)*P:=by
 let hB:=actual_ambient_Hermitian (F:=F) (ι:=ι) l
 let y:AmbientLabel F ι l→ℂ:=⇑(hB.eigenvectorBasis i)
 let c:AmbientLabel F ι l→ℂ:=fun d=>y d/(sqWeight d.val:ℂ)
 have Y0:y≠0:=by
  intro Z
  apply (hB.eigenvectorBasis.toBasis.ne_zero i)
  exact PiLp.ext (fun d=>congrFun Z d)
 have Y:(symMat (F:=F) (ι:=ι) l)*ᵥy=(ambientEigenvalues l i:ℂ)•y:=by
  funext d
  have E:=congrFun (hB.mulVec_eigenvectorBasis i) d
  change ((symMat (F:=F) (ι:=ι) l)*ᵥy) d=(hB.eigenvalues i:ℝ)•y d at E
  change ((symMat (F:=F) (ι:=ι) l)*ᵥy) d=(hB.eigenvalues i:ℂ)*y d
  rw [Complex.real_smul] at E
  exact E
 have S:factorialScaler l*ᵥc=y:=by
  funext d;rw [scaler_vec];dsimp [c]
  have E:(sqWeight d.val:ℂ)≠0:=by exact_mod_cast (sqWeight_pos d.val).ne'
  field_simp [E]
 have C0:c≠0:=by intro E;apply Y0;rw [←S,E];simp
 have EC:((ambientIntMatrix (F:=F) (ι:=ι) l).map (Int.castRingHom ℂ))*ᵥc=(ambientEigenvalues l i:ℂ)•c:=by
  apply scaler_vec_inj l
  change factorialScaler l*ᵥ(((ambientIntMatrix (F:=F) (ι:=ι) l).map (Int.castRingHom ℂ))*ᵥc)=factorialScaler l*ᵥ((ambientEigenvalues l i:ℂ)•c)
  rw [Matrix.mulVec_mulVec,←actual_factorial_similarity l,←Matrix.mulVec_mulVec,S,Y,Matrix.mulVec_smul,S]
 exact actual_vector_eigen c C0 (ambientEigenvalues l i:ℂ) EC
/-- Actual original full-color positive one-loop gap at every finite rank and degree. -/
theorem true_ambient_finite_gap{l:ℕ}(P:Poly F ι)(HP:P.IsHomogeneous l)(P0:P≠0)(γ:ℝ)(HPOS:0<γ)(HE:H P=C (γ:ℂ)*P):
 1≤(max 1 (2*(Fintype.card ι:ℝ)*((l-1:ℕ):ℝ)*(l:ℝ)))^(Fintype.card (AmbientLabel F ι l)-1)*γ:=
 actual_ambient_gap P HP P0 γ HPOS HE (ambientEigenvalues l) (actual_complete_factorization (F:=F) (ι:=ι) l) (actual_complete_eigenpacket l)
#print axioms actual_complete_factorization
#print axioms actual_complete_eigenpacket
#print axioms true_ambient_finite_gap
end AdS5CFT4.Protected.FtermBound
