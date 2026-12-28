import AdS5CFT4.SUSY.SpinningMarginalAngularRead
import AdS5CFT4.SUSY.FiniteSchurMarginalPath
/-! Exact normalized finite-color/finite-coupling source read in one
physical polarization of every integer-spin symmetric-traceless primary.
The unit two-point norm in the radial frame is (z·w)^l=1. The raw
renormalized marginal-source convention is H'=-∫_{S³} M, as in the
independently checked scalar-cylinder FH chain. This binds the complete
parity-even 3pt tensor coefficients to the actual physical marginal matrix. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpinningMarginal
open MeasureTheory Set BigOperators Complex Matrix FiniteSchur
open scoped ComplexConjugate

def q:ℂ:=(Real.sqrt 2:ℝ)
def ket:Four:=![1/q,I/q,0,0]
def bra:Four:=![1/q,-I/q,0,0]

lemma q_sq:q^2=2:=by
  unfold q
  rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

lemma q_ne:q≠0:=by
  intro E
  have H:=q_sq
  rw [E] at H
  norm_num at H

lemma ket_null:dot ket ket=0:=by
  simp [dot,ket,Fin.sum_univ_succ]
  field_simp [q_ne]
  rw [Complex.I_sq]
  ring

lemma bra_null:dot bra bra=0:=by
  simp [dot,bra,Fin.sum_univ_succ]
  field_simp [q_ne]
  rw [Complex.I_sq]
  ring

lemma bra_is_conjugate:bra=star ket:=by
  funext i
  fin_cases i <;> simp [bra,ket,q,Pi.star_apply,Complex.star_def]

lemma unit_pair:dot bra ket=1:=by
  simp [dot,bra,ket,Fin.sum_univ_succ]
  field_simp [q_ne]
  rw [Complex.I_sq,q_sq]
  ring

def measuredMatrixEntry(l m:ℕ)(c:ℕ→ℂ):ℂ:=
  -(∫s:S,threePoint l m c bra ket s ∂angular)

def coefficientRead(l m:ℕ)(c:ℕ→ℂ):ℂ:=
  if l=m then rawMixedCoefficient l c else 0

theorem actual_normalized_matrix_entry(l m:ℕ)(c:ℕ→ℂ):
    measuredMatrixEntry l m c=
      -(2*Real.pi^2:ℝ) • coefficientRead l m c:=by
  unfold measuredMatrixEntry coefficientRead
  split_ifs with E
  · subst m
    rw [actual_spinning_cylinder_equal l c bra ket bra_null ket_null,unit_pair,one_pow,mul_one]
    simp [Complex.real_smul]
  · rw [actual_spinning_cylinder_unequal l m E c bra ket bra_null ket_null,neg_zero,smul_zero]

lemma scalar_read(c:ℕ→ℂ):coefficientRead 0 0 c=c 0:=by
  simp [coefficientRead,rawMixedCoefficient,angularCoefficient]

lemma spin_one_read(c:ℕ→ℂ):coefficientRead 1 1 c=c 1-c 0/4:=by
  norm_num [coefficientRead,rawMixedCoefficient,angularCoefficient,Finset.sum_range_succ]
  ring

variable {A:Type*}[Fintype A][DecidableEq A]
def packetSource(spin:Option A→ℕ)(coeff:Option A→Option A→ℕ→ℂ):HMat A:=
  fun i j=>coefficientRead (spin i) (spin j) (coeff i j)

theorem actual_packet_source(spin:Option A→ℕ)(coeff:Option A→Option A→ℕ→ℂ):
    (fun i j=>measuredMatrixEntry (spin i) (spin j) (coeff i j))=
      marginalMatrix (packetSource spin coeff):=by
  ext i j
  rw [actual_normalized_matrix_entry,marginalMatrix,packetSource,MarginalSpectral.actual_cylinder_read]
  rw [neg_smul]

#print axioms actual_normalized_matrix_entry
#print axioms actual_packet_source
end AdS5CFT4.SUSY.SpinningMarginal
