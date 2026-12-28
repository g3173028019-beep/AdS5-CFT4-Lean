import AdS5CFT4.Perturbative.SL2MeasuredEigenPrimary
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! At every total derivative occupation, the actual measured
one-loop two-site scalar link has a complete family of genuine
collinear descendants, each propagated from its measured primary
by the actual raising operator. Nonzero last coefficients and
strictly distinct harmonic eigenvalues prove completeness. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2
open Matrix Finset Module

theorem raised_last(n:ℕ)(v:Fin (n+1)→ℝ):
    (raise n *ᵥ v) (Fin.last (n+1))=((n:ℝ)+1)*v (Fin.last n):=by
  unfold Matrix.mulVec dotProduct raise
  rw [sum_eq_single (Fin.last n)]
  · simp
  · intro j _ J
    have E:(n+1:ℕ)≠j.val:=by omega
    have F:(n+1:ℕ)≠j.val+1:=by intro e;apply J;apply Fin.ext;simp;omega
    have G:n≠j.val:=by omega
    simp [E,F,G]
  · simp

def descendants(s:ℕ):(k:ℕ)→Fin (s+k+1)→ℝ
    | 0 =>primaryVec s
    | k+1 =>raise (s+k) *ᵥ descendants s k

theorem descendants_eigen(s k:ℕ):
    occupation (s+k) *ᵥ descendants s k=(2*(harmonic s:ℝ)) • descendants s k:=by
  induction k with
  | zero=>exact primary_matrix_eigen s
  | succ k H=>
    change occupation (s+k+1) *ᵥ (raise (s+k) *ᵥ descendants s k)=
      (2*(harmonic s:ℝ)) • (raise (s+k) *ᵥ descendants s k)
    rw [Matrix.mulVec_mulVec,actual_raise_commutes,←Matrix.mulVec_mulVec,H,Matrix.mulVec_smul]

theorem descendants_last_pos(s k:ℕ):0<descendants s k (Fin.last (s+k)):=by
  induction k with
  | zero=>simp [descendants,primaryVec,weight]
  | succ k H=>
    change 0<(raise (s+k) *ᵥ descendants s k) (Fin.last (s+k+1))
    rw [raised_last]
    positivity

theorem descendants_nonzero(s k:ℕ):descendants s k≠0:=by
  intro E
  have H:=congrArg (fun v:Fin (s+k+1)→ℝ=>v (Fin.last (s+k))) E
  exact (descendants_last_pos s k).ne' H

def physicalDesc(n s:ℕ)(S:s≤n):Fin (n+1)→ℝ:=
  fun i=>descendants s (n-s) (Fin.cast (by omega) i)

theorem physicalDesc_eq(s k:ℕ)(S:s≤s+k):physicalDesc (s+k) s S=descendants s k:=by
  unfold physicalDesc
  funext i
  congr 1 <;> try omega
  exact (Fin.heq_ext_iff (by omega)).mpr rfl

theorem physicalDesc_eigen(n s:ℕ)(S:s≤n):
    occupation n *ᵥ physicalDesc n s S=(2*(harmonic s:ℝ)) • physicalDesc n s S:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le S
  rw [physicalDesc_eq]
  exact descendants_eigen s k

theorem physicalDesc_nonzero(n s:ℕ)(S:s≤n):physicalDesc n s S≠0:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le S
  rw [physicalDesc_eq]
  exact descendants_nonzero s k

theorem harmonic_strict:StrictMono (fun n:ℕ=>(harmonic n:ℝ)):=by
  apply strictMono_nat_of_lt_succ
  intro n
  change (harmonic n:ℝ)<(harmonic (n+1):ℝ)
  rw [harmonic_step_real]
  have P:0<1/(n+1:ℝ):=by positivity
  linarith

def spectrumMode(n:ℕ)(s:Fin (n+1)):Fin (n+1)→ℝ:=physicalDesc n s.val (by omega)
def spectrumEnergy(n:ℕ)(s:Fin (n+1)):ℝ:=2*(harmonic s.val:ℝ)

theorem spectrumMode_eigen(n:ℕ)(s:Fin (n+1)):
    Module.End.HasEigenvector (occupation n).mulVecLin (spectrumEnergy n s) (spectrumMode n s):=by
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    exact physicalDesc_eigen n s.val (by omega)
  · exact physicalDesc_nonzero n s.val (by omega)

theorem spectrumEnergy_injective(n:ℕ):Function.Injective (spectrumEnergy n):=by
  intro i j E
  apply Fin.ext
  apply harmonic_strict.injective
  unfold spectrumEnergy at E
  linarith

theorem spectrumMode_independent(n:ℕ):LinearIndependent ℝ (spectrumMode n):=
  Module.End.eigenvectors_linearIndependent' (occupation n).mulVecLin (spectrumEnergy n)
    (spectrumEnergy_injective n) _ (spectrumMode_eigen n)

def occupationBasis(n:ℕ):Basis (Fin (n+1)) ℝ (Fin (n+1)→ℝ):=
  basisOfLinearIndependentOfCardEqFinrank' _ (spectrumMode_independent n)
    (by simp [Module.finrank_fintype_fun_eq_card])

theorem occupationBasis_eq(n:ℕ)(s:Fin (n+1)):occupationBasis n s=spectrumMode n s:=by
  simp [occupationBasis,coe_basisOfLinearIndependentOfCardEqFinrank']

#print axioms descendants_eigen
#print axioms descendants_last_pos
#print axioms occupationBasis_eq
end AdS5CFT4.Perturbative.SL2
