import AdS5CFT4.Perturbative.SL2TraceJets

/-! # The fundamental and adjoint one-gluon color factors from traceless projection

The scalar-free null Wilson rays carry only the gauge connection. In the
standard convention Tr(TᵃTᵇ)=δᵃᵇ/2 the color propagator is half the
trace-pairing inverse on traceless matrices. Derive that inverse by applying
it to every matrix, then its sandwich on any matrix, the quadratic
fundamental Casimir, and the double commutator on actual adjoint letters.
The large-N factor of two is derived at one loop, not assumed at all couplings.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp
open Matrix Finset
open scoped BigOperators
set_option linter.unusedSimpArgs false
abbrev M (N : ℕ) := Matrix (Fin N) (Fin N) ℝ
def kδ {N : ℕ} (i j : Fin N) : ℝ := if i=j then 1 else 0
def cov {N : ℕ} (i j k l : Fin N) : ℝ := (kδ i l*kδ j k-kδ i j*kδ k l/N)/2
def contract {N : ℕ} (A : M N) (i j : Fin N) :=
  ∑ k : Fin N,∑ l : Fin N,cov i j k l*A l k
def sand {N : ℕ} (A : M N) : M N :=
  fun i j=>∑ k : Fin N,∑ l : Fin N,cov i k l j *A k l
def Cf (N : ℕ) : ℝ := ((N:ℝ)^2-1)/(2*N)

theorem trace_dual {N : ℕ} (A : M N) (i j : Fin N) :
    contract A i j=(A i j-kδ i j*A.trace/N)/2 := by
  have E (k l : Fin N) : cov i j k l*A l k=
      ((if l=i ∧ k=j then A i j else 0)-
        (if k=l then (kδ i j/N)*A k k else 0))/2 := by
    unfold cov kδ
    split_ifs <;> subst_vars <;> simp_all <;> ring
  simp only [contract,E,←Finset.sum_div,Finset.sum_sub_distrib]
  have X (k : Fin N) : (∑ l : Fin N,if l=i ∧ k=j then A i j else 0)=(if k=j then A i j else 0) :=by
    by_cases h : k=j <;>simp [h]
  simp [X,←Finset.mul_sum,Matrix.trace,Matrix.diag_apply];ring

theorem sandwich {N : ℕ} (A : M N) (i j : Fin N) :
    sand A i j=(kδ i j*A.trace-A i j/N)/2 := by
  have E (k l : Fin N) : cov i k l j*A k l=
      ((if l=k then kδ i j*A k k else 0)-
        (if k=i ∧ l=j then A i j/N else 0))/2 := by
    unfold cov kδ
    split_ifs <;> subst_vars <;> simp_all <;> ring
  simp only [sand,E,←Finset.sum_div,Finset.sum_sub_distrib]
  have X (k : Fin N) : (∑ l : Fin N,if k=i ∧ l=j then A i j/N else 0)=(if k=i then A i j/N else 0) :=by
    by_cases h : k=i <;>simp [h]
  simp [X,←Finset.mul_sum,Matrix.trace,Matrix.diag_apply]

theorem fundamental_color {N : ℕ} (hn : 0<N) : sand (1:M N)=Cf N • (1:M N) :=by
  ext i j;rw [sandwich]
  by_cases h : i=j
  · subst j;simp [kδ,Cf,Matrix.smul_apply,smul_eq_mul];field_simp
  · simp [kδ,h,Matrix.one_apply,Matrix.smul_apply]

/-- Covariance-contracted [T,[T,A]] in the adjoint representation, using
the fundamental quadratic matrix on both external ends. -/
def doubleComm {N : ℕ} (A : M N) := sand (1:M N)*A + A*sand (1:M N)-(2:ℝ) • sand A

theorem adjoint_color {N : ℕ} (hn : 0<N) (A : M N) (hA : A.trace=0) :
    doubleComm A=(N:ℝ) • A := by
  rw [doubleComm,fundamental_color hn,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  ext i j
  simp [sandwich,hA,Cf,Matrix.smul_apply,smul_eq_mul]
  field_simp;ring

end AdS5CFT4.Perturbative.NullCusp
#print axioms AdS5CFT4.Perturbative.NullCusp.trace_dual
#print axioms AdS5CFT4.Perturbative.NullCusp.adjoint_color
