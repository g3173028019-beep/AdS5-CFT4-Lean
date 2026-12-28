import AdS5CFT4.SUSY.N4ScalarHeatTrace
/-! Actual constant scalar mass-operator trace relevant to
the four-dimensional one-loop local potential pole:
1/2 bosonic ten-component Feynman-gauge trace, minus the
complex scalar ghost trace, minus 1/4 the complexified 16 MW
fermion squared-operator trace. These determinant weights
and the local flat constant-coefficient heat formula are
physical inputs; we prove the exact finite matrix trace
cancellation, without requiring commuting scalar backgrounds,
positivity or a full off-shell quantum effective potential. -/
noncomputable section
namespace AdS5CFT4.SUSY.ScalarHeat
open Matrix BigOperators
open scoped Matrix Kronecker
variable {κ:Type*}[Fintype κ][DecidableEq κ]
def vectorMass(S:ColorM κ)(R:Curv κ):Matrix (V10×κ) (V10×κ) ℂ:=
 (1:Matrix V10 V10 ℂ) ⊗ₖ S + (2:ℂ) • vSpin R
def fermionMass8(S:ColorM κ)(R:Curv κ):Matrix (Spin8×κ) (Spin8×κ) ℂ:=
 (1:M8) ⊗ₖ S+(1/2:ℂ) • fSpin R
def fermionMass16(S:ColorM κ)(R:Curv κ):Matrix (Fin 2×(Spin8×κ)) (Fin 2×(Spin8×κ)) ℂ:=
 (1:Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ fermionMass8 S R

lemma traceSquareSum{ι:Type*}[Fintype ι][DecidableEq ι](A B:Matrix ι ι ℂ)(c:ℂ):
 ((A+c • B)*(A+c • B)).trace=(A*A).trace+2*c*(A*B).trace+c^2*(B*B).trace:=by
 simp only [mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
 rw [Matrix.trace_mul_comm B A]
 ring
lemma common_square{ι:Type*}[Fintype ι][DecidableEq ι](S:ColorM κ):
 (((1:Matrix ι ι ℂ) ⊗ₖ S)*((1:Matrix ι ι ℂ) ⊗ₖ S)).trace=
 (Fintype.card ι:ℂ)*(S*S).trace:=by
 rw [←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.trace_kronecker,Matrix.trace_one]

theorem vector_mass_square_trace(S:ColorM κ)(R:Curv κ)(sk:∀i j,R j i= -R i j)(diag:∀i,R i i=0):
 (vectorMass S R*vectorMass S R).trace=10*(S*S).trace-4*colorNorm R:=by
 unfold vectorMass
 rw [traceSquareSum,common_square,trace_vSpin_scalar R S diag,trace_vSpin_square R sk]
 norm_num [V10,AdS5CFT4.SUSY.TwoLoop.SixAxis,Fintype.card_sum,Fintype.card_fin]
 ring
theorem fermion_mass8_square_trace(S:ColorM κ)(R:Curv κ)(sk:∀i j,R j i= -R i j)(diag:∀i,R i i=0):
 (fermionMass8 S R*fermionMass8 S R).trace=8*(S*S).trace-4*colorNorm R:=by
 unfold fermionMass8
 rw [traceSquareSum,common_square,trace_fSpin_scalar R S diag,trace_fSpin_square R sk diag]
 norm_num [Spin8,Fintype.card_sum,Fintype.card_fin]
 ring
theorem fermion_mass16_square_trace(S:ColorM κ)(R:Curv κ)(sk:∀i j,R j i= -R i j)(diag:∀i,R i i=0):
 (fermionMass16 S R*fermionMass16 S R).trace=16*(S*S).trace-8*colorNorm R:=by
 unfold fermionMass16
 rw [common_square,fermion_mass8_square_trace S R sk diag]
 norm_num [Fintype.card_fin]
 ring

theorem selected_scalar_heat_supertrace(S:ColorM κ)(R:Curv κ)(sk:∀i j,R j i= -R i j)(diag:∀i,R i i=0):
 (1/2:ℂ)*(vectorMass S R*vectorMass S R).trace-(S*S).trace-
 (1/4:ℂ)*(fermionMass16 S R*fermionMass16 S R).trace=0:=by
 rw [vector_mass_square_trace S R sk diag,fermion_mass16_square_trace S R sk diag]
 ring
#print axioms vector_mass_square_trace
#print axioms fermion_mass16_square_trace
#print axioms selected_scalar_heat_supertrace
end AdS5CFT4.SUSY.ScalarHeat
