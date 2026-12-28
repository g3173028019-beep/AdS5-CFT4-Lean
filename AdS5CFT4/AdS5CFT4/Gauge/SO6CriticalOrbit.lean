import AdS5CFT4.Gauge.SO6CriticalMatrix
import Mathlib.LinearAlgebra.Matrix.Permutation
/-! Exact real orthogonal spectral conjugation, with a determinant-sign
correction commuting with every diagonal scalar. Thus the classification
is by SO(6), not merely unoriented O(6) or a formal list of eigenvalues. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix Unitary
open scoped BigOperators
def orthogonalPair(O:Mat):Prop:=O*Oᵀ=1∧Oᵀ*O=1
def specialOrthogonal(O:Mat):Prop:=orthogonalPair O∧O.det=1
def scalarConjugate(O D:Mat):Mat:=O*D*Oᵀ
theorem orthogonal_mul {A B:Mat}(hA:orthogonalPair A)(hB:orthogonalPair B):
    orthogonalPair (A*B):=by
  constructor
  · rw [Matrix.transpose_mul]
    have E:(A*B)*(Bᵀ*Aᵀ)=A*(B*Bᵀ)*Aᵀ:=by simp only [Matrix.mul_assoc]
    rw [E,hB.1,mul_one,hA.1]
  · rw [Matrix.transpose_mul]
    have E:(Bᵀ*Aᵀ)*(A*B)=Bᵀ*(Aᵀ*A)*B:=by simp only [Matrix.mul_assoc]
    rw [E,hA.2,mul_one,hB.2]
theorem conjugate_mul(O P D:Mat):
    scalarConjugate (O*P) D=scalarConjugate O (scalarConjugate P D):=by
  simp [scalarConjugate,Matrix.transpose_mul,Matrix.mul_assoc]

theorem perm_orthogonal(σ:Equiv.Perm (Fin 6)):
    orthogonalPair (σ.permMatrix ℝ):=by
  constructor
  · rw [Matrix.transpose_permMatrix,←Matrix.permMatrix_mul,inv_mul_cancel,Matrix.permMatrix_one]
  · rw [Matrix.transpose_permMatrix,←Matrix.permMatrix_mul,mul_inv_cancel,Matrix.permMatrix_one]
theorem perm_conjugate_diagonal(σ:Equiv.Perm (Fin 6))(v:EigenSix):
    scalarConjugate (σ.permMatrix ℝ) (diagonal v)=diagonal (v∘σ):=by
  apply Matrix.mulVec_injective
  funext x
  let P:Mat:=σ.permMatrix ℝ
  change (P*diagonal v*Pᵀ)*ᵥx=diagonal (v∘σ)*ᵥx
  rw [←Matrix.mulVec_mulVec x (P*diagonal v) Pᵀ,
    ←Matrix.mulVec_mulVec (Pᵀ*ᵥx) P (diagonal v)]
  unfold P
  rw [Matrix.transpose_permMatrix]
  simp only [Matrix.permMatrix_mulVec]
  funext i
  simp [Matrix.mulVec_diagonal,Function.comp_apply]

def determinantFlip(O:Mat):Mat:=diagonal (fun i:Fin 6=>if i=0 then O.det else 1)
theorem orthogonal_det_square {O:Mat}(h:orthogonalPair O):O.det*O.det=1:=by
  have E:=congrArg Matrix.det h.1
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at E
  exact E
theorem flip_det(O:Mat):(determinantFlip O).det=O.det:=by
  unfold determinantFlip
  rw [Matrix.det_diagonal,Fin.prod_univ_succ]
  simp
theorem flip_transpose(O:Mat):(determinantFlip O)ᵀ=determinantFlip O:=by
  simp [determinantFlip]
theorem flip_sq {O:Mat}(h:orthogonalPair O):
    determinantFlip O*determinantFlip O=1:=by
  unfold determinantFlip
  rw [Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  congr 1
  funext i
  by_cases e:i=0
  · simp [e,orthogonal_det_square h]
  · simp [e]
theorem flip_diagonal {O:Mat}(h:orthogonalPair O)(v:EigenSix):
    scalarConjugate (determinantFlip O) (diagonal v)=diagonal v:=by
  unfold scalarConjugate
  rw [flip_transpose]
  unfold determinantFlip
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases e:i=0
  · simp only [e,ite_true,Pi.mul_apply]
    calc
      O.det*v 0*O.det=(O.det*O.det)*v 0:=by ring
      _=v 0:=by rw [orthogonal_det_square h,one_mul]
  · simp [e]
theorem oriented_eigenbasis {O:Mat}(h:orthogonalPair O)(v:EigenSix):
    ∃U:Mat,specialOrthogonal U∧scalarConjugate U (diagonal v)=scalarConjugate O (diagonal v):=by
  have hf:orthogonalPair (determinantFlip O):=by
    rw [orthogonalPair,flip_transpose]
    exact ⟨flip_sq h,flip_sq h⟩
  refine ⟨O*determinantFlip O,⟨orthogonal_mul h hf,?_⟩,?_⟩
  · rw [Matrix.det_mul,flip_det,orthogonal_det_square h]
  · rw [conjugate_mul,flip_diagonal h]

theorem real_spectral_conjugation {T:Mat}(h:T.IsHermitian):
    ∃O:Mat,orthogonalPair O∧T=scalarConjugate O (diagonal (eigenSix h)):=by
  let O:Mat:=h.eigenvectorUnitary
  have l:O*Oᵀ=1:=by
    simpa [O,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self h.eigenvectorUnitary
  have r:Oᵀ*O=1:=by
    simpa [O,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  refine ⟨O,⟨l,r⟩,?_⟩
  have E:=h.spectral_theorem
  simpa [conjStarAlgAut_apply,scalarConjugate,O,eigenSix,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using E

def squashVector(b:ℝ):EigenSix:=fun i=>if i=0 then 3*b else b
def squashMatrix(b:ℝ):Mat:=diagonal (squashVector b)
theorem squash_permuted(b:ℝ)(i:Fin 6):
    diagonal (fun k:Fin 6=>if k=i then 3*b else b)=
      scalarConjugate ((Equiv.swap i 0).permMatrix ℝ) (squashMatrix b):=by
  rw [squashMatrix,perm_conjugate_diagonal]
  congr 1
  funext k
  have H:Equiv.swap i (0:Fin 6) k=0↔k=i:=by
    constructor
    · intro e
      apply (Equiv.swap i 0).injective
      rw [e,Equiv.swap_apply_left]
    · rintro rfl;exact Equiv.swap_apply_left _ _
  simp [squashVector,H]

theorem actual_critical_orbit {T:Mat}(h:T.PosDef)(dt:T.det=1)(stat:potentialStationary T):
    T=1∨∃b:ℝ,0<b∧3*b^6=1∧∃O:Mat,specialOrthogonal O∧T=scalarConjugate O (squashMatrix b):=by
  obtain ⟨U,hU,E⟩:=real_spectral_conjugation h.1
  rcases actual_matrix_critical_spectrum h dt stat with all|one
  · left
    rw [all] at E
    rw [show (diagonal (fun _:Fin 6=>(1:ℝ)):Mat)=1 by rw [←Matrix.diagonal_one]] at E
    simpa [scalarConjugate,hU.1] using E
  · right
    obtain ⟨i,b,bp,bn,V⟩:=one
    rw [V,squash_permuted,←conjugate_mul] at E
    let P:Mat:=(Equiv.swap i 0).permMatrix ℝ
    have H:orthogonalPair (U*P):=orthogonal_mul hU (perm_orthogonal _)
    obtain ⟨O,ho,EO⟩:=oriented_eigenbasis H (squashVector b)
    refine ⟨b,bp,bn,O,ho,?_⟩
    change T=scalarConjugate O (diagonal (squashVector b))
    rw [EO]
    exact E

#print axioms oriented_eigenbasis
#print axioms real_spectral_conjugation
#print axioms actual_critical_orbit
end AdS5CFT4.Gauge.SO6
