import AdS5CFT4.SUSY.FermionicTraceRank
/-! Universal polarization of the genuinely odd finite-color
matrix. Substitution of any collection of ordinary complex
matrices in independent Grassmann slots preserves the original
matrix nilpotence; this is the matrix standard-polynomial
rather than the scalar fundamental trace identity. -/
noncomputable section
namespace AdS5CFT4.SUSY.FermionicTracePolarization
open AdS5CFT4.Protected.FermionTrace AdS5CFT4.Protected.Gaugino Matrix Finset
open scoped Classical BigOperators
abbrev E(I : Type*) := ExteriorAlgebra ℂ (I→ℂ)

def loadVec {N : ℕ} {I : Type*} (X : I→Matrix (Fin N) (Fin N) ℂ) :
    V (N*N)→ₗ[ℂ] (I→ℂ) where
  toFun v a := ∑ p : Color N, v (colorMode p)*X a p.1 p.2
  map_add' v u := by ext a; simp [add_mul,sum_add_distrib]
  map_smul' c v := by ext a; simp [mul_assoc, mul_sum,smul_eq_mul]

lemma readLoad {N : ℕ} {I : Type*} (X : I→Matrix (Fin N) (Fin N) ℂ) (p : Color N) :
    loadVec X (basis (colorMode p)) = fun a=>X a p.1 p.2 := by
  funext a
  change (∑ q : Color N, kr (colorMode p) (colorMode q)*X a q.1 q.2)=_
  rw [sum_eq_single p]
  · simp [kr]
  · intro q _ hq
    have H : colorMode p≠colorMode q := fun h=>hq ((mode_eq p q).mp h).symm
    simp [kr,H]
  · simp

def polMat {I : Type*} [Fintype I] {N : ℕ} (X : I→Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) (E I) :=
  fun i j=>∑ a:I, X a i j • ExteriorAlgebra.ι ℂ (Pi.single a 1)

theorem actual_substitution {I : Type*} [Fintype I] {N : ℕ}
    (X : I→Matrix (Fin N) (Fin N) ℂ) :
    (mat N).map (ExteriorAlgebra.map (loadVec X)).toRingHom=polMat X := by
  ext i j
  change ExteriorAlgebra.map (loadVec X) (gen (i,j)) = _
  rw [gen,ExteriorAlgebra.map_apply_ι,readLoad]
  unfold polMat
  simp_rw [←map_smul,←map_sum]
  apply congrArg (ExteriorAlgebra.ι ℂ)
  funext a
  rw [Finset.sum_apply]
  simp [Pi.single_apply,smul_eq_mul,mul_ite]

theorem actual_loaded_nilpotent {I : Type*} [Fintype I] {N : ℕ}
    (X : I→Matrix (Fin N) (Fin N) ℂ) :
    polMat X^(2*N)=0 := by
  have H := FermionicTraceRank.actual_odd_matrix_nilpotence N
  have E := congrArg (fun M : Matrix (Fin N) (Fin N) (Fock N)=>
    M.map (ExteriorAlgebra.map (loadVec X)).toRingHom) H
  rw [Matrix.map_pow,actual_substitution,Matrix.map_zero _ (map_zero _)] at E
  exact E

#print axioms actual_loaded_nilpotent
end AdS5CFT4.SUSY.FermionicTracePolarization
