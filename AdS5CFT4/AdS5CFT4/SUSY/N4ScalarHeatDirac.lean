import AdS5CFT4.SUSY.N4ScalarHeatCancellation
import AdS5CFT4.Perturbative.SudakovAdjointCasimir
/-! Recover the internal fermion squared operator from the actual
internal Clifford Dirac map and all six adjoint commutators.
No order interchange of noncommuting colour matrices is assumed.
Attach the commutator identities to synthetic finite ranks using
the actual original matrix insertion ad(B). -/
noncomputable section
namespace AdS5CFT4.SUSY.ScalarHeat
open Matrix BigOperators AdS5CFT4.SUSY.TwoLoop
open scoped Matrix Kronecker
variable {κ:Type*}[Fintype κ][DecidableEq κ]
def commonMass(D:SixAxis→ColorM κ):ColorM κ:=∑i:SixAxis,D i*D i
def commCurv(D:SixAxis→ColorM κ):Curv κ:=fun i j=>D i*D j-D j*D i
def diracMass(D:SixAxis→ColorM κ):Matrix (Spin8×κ) (Spin8×κ) ℂ:=
 ∑i:SixAxis,γ i ⊗ₖ D i
def orderedPair(D:SixAxis→ColorM κ):Matrix (Spin8×κ) (Spin8×κ) ℂ:=
 ∑i:SixAxis,∑j:SixAxis,(γ i*γ j) ⊗ₖ (D i*D j)
def exchangedPair(D:SixAxis→ColorM κ):Matrix (Spin8×κ) (Spin8×κ) ℂ:=
 ∑i:SixAxis,∑j:SixAxis,(γ j*γ i) ⊗ₖ (D i*D j)
lemma dirac_mass_pair(D:SixAxis→ColorM κ):diracMass D*diracMass D=orderedPair D:=by
 unfold diracMass orderedPair
 simp only [Matrix.sum_mul,Matrix.mul_sum,←Matrix.mul_kronecker_mul]
 rw [Finset.sum_comm]
lemma comm_curv_pair(D:SixAxis→ColorM κ):fSpin (commCurv D)=orderedPair D-exchangedPair D:=by
 unfold fSpin commCurv orderedPair exchangedPair
 have K(A:M8)(B C:ColorM κ):A ⊗ₖ (B-C)=A ⊗ₖ B-A ⊗ₖ C:=by
  ext ⟨i,b⟩ ⟨j,c⟩
  simp only [Matrix.kronecker_apply,Matrix.sub_apply,mul_sub]
 simp only [K,Finset.sum_sub_distrib]
 have H:(∑i:SixAxis,∑j:SixAxis,(γ i*γ j) ⊗ₖ (D j*D i))=
    ∑i:SixAxis,∑j:SixAxis,(γ j*γ i) ⊗ₖ (D i*D j):=Finset.sum_comm
 rw [H]
lemma pair_symmetric(D:SixAxis→ColorM κ):
 orderedPair D+exchangedPair D=(2:ℂ) • ((1:M8) ⊗ₖ commonMass D):=by
 unfold orderedPair exchangedPair commonMass
 simp only [←Finset.sum_add_distrib,←Matrix.add_kronecker,gamma_cliff,Matrix.smul_kronecker]
 ext ⟨s,b⟩ ⟨t,c⟩
 simp only [Matrix.sum_apply,Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,delta,mul_ite,
   mul_one,mul_zero,ite_mul,zero_mul,Finset.mul_sum]
 simp
theorem actual_Dirac_mass_square(D:SixAxis→ColorM κ):
 diracMass D*diracMass D=fermionMass8 (commonMass D) (commCurv D):=by
 unfold fermionMass8
 rw [dirac_mass_pair,comm_curv_pair]
 have H:=pair_symmetric D
 have E:exchangedPair D=(2:ℂ) • ((1:M8) ⊗ₖ commonMass D)-orderedPair D:=eq_sub_of_add_eq' H
 rw [E]
 module
theorem actual_internal_supertrace(D:SixAxis→ColorM κ):
 (1/2:ℂ)*(vectorMass (commonMass D) (commCurv D)*vectorMass (commonMass D) (commCurv D)).trace-
 (commonMass D*commonMass D).trace-
 (1/2:ℂ)*((diracMass D*diracMass D)*(diracMass D*diracMass D)).trace=0:=by
 rw [actual_Dirac_mass_square]
 have sk:∀i j,commCurv D j i= -commCurv D i j:=by
  intro i j;unfold commCurv;abel
 have diag:∀i,commCurv D i i=0:=by intro i;simp [commCurv]
 rw [vector_mass_square_trace _ _ sk diag,fermion_mass8_square_trace _ _ sk diag]
 ring

open AdS5CFT4.Perturbative.AdjointBox AdS5CFT4.Perturbative.ThermalHard
open AdS5CFT4.Perturbative.SudakovColor
lemma actual_scalar_curvature_read{N:ℕ}(B:SixAxis→M N)(i j:SixAxis):
 commCurv (fun i=>insertion (B i)) i j=insertion (bracket (B i) (B j)):=by
 unfold commCurv
 rw [insertion_bracket]
theorem actual_matrix_scalar_heat{N:ℕ}(B:SixAxis→M N):
 let D:=fun i=>insertion (B i)
 (1/2:ℂ)*(vectorMass (commonMass D) (commCurv D)*vectorMass (commonMass D) (commCurv D)).trace-
 (commonMass D*commonMass D).trace-
 (1/2:ℂ)*((diracMass D*diracMass D)*(diracMass D*diracMass D)).trace=0:=
 actual_internal_supertrace (fun i=>insertion (B i))
#print axioms actual_Dirac_mass_square
#print axioms actual_scalar_curvature_read
#print axioms actual_matrix_scalar_heat
end AdS5CFT4.SUSY.ScalarHeat
