import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
noncomputable section
namespace AdS5CFT4.Gauge.HydroSpectrum
open Matrix Real
abbrev Mat:=Matrix (Fin 3) (Fin 3) ℝ
abbrev Vec:=Fin 3→ℝ

def symmetricReduced(C H:Mat):Mat:=C*H*Cᵀ
def driftMatrix(C H:Mat):Mat:=Cᵀ*C*H

theorem reduced_hermitian(C H:Mat)(hs:H.IsHermitian):(symmetricReduced C H).IsHermitian:=by
  simpa [symmetricReduced] using Matrix.isHermitian_mul_mul_conjTranspose C hs

theorem reduced_quadratic(C H:Mat)(x:Vec):
    x ⬝ᵥ (symmetricReduced C H *ᵥ x)=(Cᵀ *ᵥ x) ⬝ᵥ (H *ᵥ (Cᵀ *ᵥ x)):=by
  unfold symmetricReduced
  rw [←mulVec_mulVec,←mulVec_mulVec]
  rw [←dotProduct_comm (H *ᵥ (Cᵀ *ᵥ x)) (Cᵀ *ᵥ x)]
  simpa only [transpose_transpose] using dotProduct_transpose_mulVec Cᵀ x (H *ᵥ (Cᵀ *ᵥ x))

theorem drift_intertwine(C H:Mat)(x:Vec):driftMatrix C H *ᵥ (Cᵀ *ᵥ x)=Cᵀ *ᵥ (symmetricReduced C H *ᵥ x):=by
  unfold driftMatrix symmetricReduced
  simp only [mulVec_mulVec,mul_assoc]

theorem drift_real_basis(C H:Mat)(CU:IsUnit C)(hs:H.IsHermitian):
    ∃P:Mat,IsUnit P∧∃lam:Fin 3→ℝ,driftMatrix C H*P=P*diagonal lam:=by
  let B:=symmetricReduced C H
  have hB:B.IsHermitian:=reduced_hermitian C H hs
  let U:Mat:=hB.eigenvectorUnitary
  have UU:IsUnit U:=Unitary.isUnit_coe
  let lam:=hB.eigenvalues
  have E:B*U=U*diagonal lam:=by
    ext i j
    have T:=congrFun (hB.mulVec_eigenvectorBasis j) i
    rw [mul_diagonal,Matrix.mul_apply]
    simpa [U,lam,mul_apply,mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm] using T
  refine ⟨Cᵀ*U,((by rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose,←Matrix.isUnit_iff_isUnit_det];exact CU : IsUnit Cᵀ)).mul UU,lam,?_⟩
  calc
    _=Cᵀ*(B*U):=by unfold driftMatrix B symmetricReduced;simp only [mul_assoc]
    _=_:=by rw [E,mul_assoc]

theorem negative_direction_drift_eigen(C H:Mat)(CU:IsUnit C)(hs:H.IsHermitian)(neg:∃a:Vec,a ⬝ᵥ (H *ᵥ a)<0):
    ∃lam:ℝ,lam<0∧∃u:Vec,u≠0∧driftMatrix C H *ᵥ u=lam • u:=by
  let B:=symmetricReduced C H
  have hB:B.IsHermitian:=reduced_hermitian C H hs
  have Ct:IsUnit Cᵀ:=(by rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose,←Matrix.isUnit_iff_isUnit_det];exact CU : IsUnit Cᵀ)
  obtain ⟨a,an⟩:=neg
  obtain ⟨x,X⟩:=(Matrix.mulVec_surjective_iff_isUnit.mpr Ct) a
  have N:¬B.PosSemidef:=by
    intro P
    have T:=P.dotProduct_mulVec_nonneg x
    have Q:0≤x ⬝ᵥ (B *ᵥ x):=by simpa using T
    rw [reduced_quadratic C H x,X] at Q
    exact (not_lt_of_ge Q) an
  have E:∃i:Fin 3,hB.eigenvalues i<0:=by
    by_contra! H0
    apply N
    exact (hB.posSemidef_iff_eigenvalues_nonneg).mpr (fun i=>H0 i)
  obtain ⟨i,in0⟩:=E
  let w:Vec:=⇑(hB.eigenvectorBasis i)
  have wn:w≠0:=by
    intro V
    have W:hB.eigenvectorBasis i=0:=by apply PiLp.ext;intro j;exact congrFun V j
    exact (hB.eigenvectorBasis.toBasis.ne_zero i) W
  let u:=Cᵀ *ᵥ w
  have un:u≠0:=by
    intro Z
    apply wn
    apply Matrix.mulVec_injective_of_isUnit Ct
    simpa [u] using Z
  refine ⟨hB.eigenvalues i,in0,u,un,?_⟩
  rw [drift_intertwine C H w]
  change Cᵀ *ᵥ (B *ᵥ w)=hB.eigenvalues i • (Cᵀ *ᵥ w)
  rw [show B *ᵥ w=hB.eigenvalues i • w from hB.mulVec_eigenvectorBasis i,mulVec_smul]
#print axioms drift_real_basis
#print axioms negative_direction_drift_eigen
end AdS5CFT4.Gauge.HydroSpectrum
