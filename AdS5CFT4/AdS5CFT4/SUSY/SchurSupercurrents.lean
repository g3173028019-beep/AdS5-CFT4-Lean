import AdS5CFT4.SUSY.SchurGaugeWick
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
/-! Free-field supercurrent OPE coefficients of the small N=4 algebra,
Beem et al. arXiv:1312.5344 (5.61)--(5.67). The actual odd fields belong
to an exterior algebra, hence same-flavour contractions vanish by the
alternating relation rather than by ordinary commutative multiplication.
The mixed single pole uses the Taylor term of the boson left uncontracted
by the ghost double pole. BRST closedness and higher generators remain
distinct from these singular OPE coefficient equalities. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset Real
abbrev GAlg(D:ℕ):=ExteriorAlgebra ℝ ((Fin D→ℝ)×(Fin D→ℝ))
def b {D:ℕ}(a:Fin D):GAlg D:=ExteriorAlgebra.ι ℝ (Pi.single a 1,0)
def dc {D:ℕ}(a:Fin D):GAlg D:=ExteriorAlgebra.ι ℝ (0,Pi.single a 1)
theorem actual_normalization:sqrt 2*(-sqrt 2)=(-2:ℝ):=by
  nlinarith [sq_sqrt (show 0≤(2:ℝ) by norm_num)]
/-- The same-type odd supercurrent contractions leave equal odd factors
at coincidence after the symplectic single contraction. -/
def samePole {D:ℕ}(g:Fin D→GAlg D)(i j:Fin 2):GAlg D:=
 ∑a,(2*eps i j) • (g a*g a)
theorem actual_same_b {D:ℕ}(i j:Fin 2):samePole (D:=D) b i j=0:=by
  unfold samePole b;simp [ExteriorAlgebra.ι_sq_zero]
theorem actual_same_dc {D:ℕ}(i j:Fin 2):samePole (D:=D) dc i j=0:=by
  unfold samePole dc;simp [ExteriorAlgebra.ι_sq_zero]
def Js {D:ℕ}(q:Fin D→Fin 2→ℝ)(i j:Fin 2):ℝ:=∑a,-q a i*q a j/2
def dJs {D:ℕ}(q dq:Fin D→Fin 2→ℝ)(i j:Fin 2):ℝ:=∑a,-(dq a i*q a j+q a i*dq a j)/2
def thirdWick(D:ℕ)(i j:Fin 2):ℝ:=
 ∑a:Fin D,(sqrt 2*(-sqrt 2))*k eps ⟨i,0⟩ ⟨j,0⟩*k geps ⟨0,0⟩ ⟨1,1⟩
def secondWick {D:ℕ}(q:Fin D→Fin 2→ℝ)(i j:Fin 2):ℝ:=
 ∑a,(sqrt 2*(-sqrt 2))*k geps ⟨0,0⟩ ⟨1,1⟩*q a i*q a j
def localStress (q dq:Fin 2→ℝ):ℝ:=(q 0*dq 1-dq 0*q 1)/2
def totalStress {D:ℕ}(q dq:Fin D→Fin 2→ℝ):GAlg D:=
 ∑a,(localStress (q a) (dq a) • (1:GAlg D)-b a*dc a)
def singleWickSuper {D:ℕ}(q dq:Fin D→Fin 2→ℝ)(i j:Fin 2):GAlg D:=
 ∑a,(((sqrt 2*(-sqrt 2))*k geps ⟨0,0⟩ ⟨1,1⟩*dq a i*q a j) • (1:GAlg D)+
  ((sqrt 2*(-sqrt 2))*k eps ⟨i,0⟩ ⟨j,0⟩) • (b a*dc a))
lemma basic_super_contract(i j:Fin 2):
 k eps ⟨i,0⟩ ⟨j,0⟩=eps i j ∧ k geps ⟨0,0⟩ ⟨1,1⟩=1:=by norm_num [k,geps]
theorem actual_third(D:ℕ)(i j:Fin 2):thirdWick D i j= -2*(D:ℝ)*eps i j:=by
  simp [thirdWick,actual_normalization,(basic_super_contract i j).1,(basic_super_contract i j).2];ring
theorem actual_second {D:ℕ}(q:Fin D→Fin 2→ℝ)(i j:Fin 2):
 secondWick q i j=4*Js q i j:=by
  unfold secondWick Js;rw [mul_sum]
  apply sum_congr rfl;intro a _
  rw [actual_normalization,(basic_super_contract i j).2];ring
lemma scalar_identity(q dq:Fin 2→ℝ)(i j:Fin 2):
 -2*dq i*q j=(2*eps i j)*localStress q dq-(dq i*q j+q i*dq j):=by
  fin_cases i <;>fin_cases j <;>simp [eps,localStress] <;>ring
theorem actual_mixed_super {D:ℕ}(q dq:Fin D→Fin 2→ℝ)(i j:Fin 2):
 singleWickSuper q dq i j=(2*eps i j) • totalStress q dq+(2*dJs q dq i j) • (1:GAlg D):=by
  unfold singleWickSuper totalStress dJs
  rw [Finset.smul_sum,Finset.mul_sum,Finset.sum_smul,←Finset.sum_add_distrib]
  apply sum_congr rfl;intro a _
  rw [actual_normalization,(basic_super_contract i j).1,(basic_super_contract i j).2]
  rw [mul_one,scalar_identity]
  module
/-- Current–supercurrent single pole, expressed immediately in the actual
fermionic field values rather than a doublet representation postulate. -/
def currentSuperPole {D:ℕ}(q:Fin D→Fin 2→ℝ)(g:Fin D→GAlg D)(i j k:Fin 2):GAlg D:=
 ∑a,(-sqrt 2/2*(eps i k*q a j+eps j k*q a i)) • g a
def superField {D:ℕ}(q:Fin D→Fin 2→ℝ)(g:Fin D→GAlg D)(i:Fin 2):GAlg D:=
 ∑a,(sqrt 2*q a i) • g a
lemma eps_antisym(i j:Fin 2):eps i j= -eps j i:=by fin_cases i <;>fin_cases j <;>norm_num [eps]
theorem actual_current_super {D:ℕ}(q:Fin D→Fin 2→ℝ)(g:Fin D→GAlg D)(i j k:Fin 2):
 currentSuperPole q g i j k=(eps k i/2) • superField q g j+(eps k j/2) • superField q g i:=by
  unfold currentSuperPole superField
  rw [Finset.smul_sum,Finset.smul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl;intro a _
  rw [eps_antisym i k,eps_antisym j k]
  module
#print axioms actual_same_b
#print axioms actual_third
#print axioms actual_second
#print axioms actual_mixed_super
#print axioms actual_current_super
end AdS5CFT4.SUSY.Schur
