import AdS5CFT4.Protected.CenterFermionGround
import AdS5CFT4.Protected.MatrixCenterOscillator
import AdS5CFT4.Protected.ExtremalTwoFermion
/-! # What happens to the two orthogonal U(2) Young states?
On traceless matrices (2) and (1,1) are opposite, not independent. Their
actual reduced Gaussian Gram is [[3/2,-3/2],[-3/2,3/2]], unlike the full
U(2) answer diag(6,2). Entries are computed in the probability integral. -/
noncomputable section
namespace AdS5CFT4.Protected.WickReal.TwoBox
open MvPolynomial Finset
open TraceSplit (P tr centerDeriv)
open AdS5CFT4.Protected.ExtremeTrace (three group)
open AdS5CFT4.Protected.ExtremeTrace.Fermion (finite_all exactColor exactNorm exact_two fall)
open AdS5CFT4.Moduli.LLM.Edge (center_adjoint)
open AdS5CFT4.Moduli.LLM.Radial
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj inner_sub_left inner_sub_right)
open scoped ComplexConjugate
def state (N:ℕ)(q:Trace2):P N:=C q.double*(tr N 1)^2+C q.single*tr N 2
abbrev Mfull:=tr 2 2
abbrev Mone:=tr 2 1
abbrev Z:=Traceless.project 2
abbrev F:=Z Mfull
lemma half:(2:P 2)*C (1/2:ℂ)=1:=by
 rw [←show C (2:ℂ)=(2:P 2) from map_ofNat _ 2,←map_mul];norm_num
lemma firstZ:Z (tr 2 1)=0:=by
 rw [Center.projected_trace]
 norm_num [Center.shiftedLetter,Center.offset,Finset.sum_range_succ,mc,trace_zero] <;> linear_combination -(tr 2 1)*half
lemma quadratic:Z Mfull=Mfull-C (1/2:ℂ)*Mone^2:=by
 rw [Center.projected_trace]
 have two:M 2 (2:Letters)=2:=by simp [M]
 norm_num [Center.shiftedLetter,Center.offset,Finset.sum_range_succ,mc,trace_zero,two] <;> linear_combination C (1/2:ℂ)*(tr 2 1)^2*half
lemma full_sq:Gaussian.inner Mfull Mfull=8:=by
 rw [exact_two 2 2 (by decide)];norm_num [exactNorm,fall,Nat.descFactorial]
lemma mixed:Gaussian.inner (Mone^2) Mfull=4:=by
 have e:=finite_all 2 1 1 (by decide) (by decide)
 norm_num [three,group,exactColor,fall,Nat.descFactorial] at e;simpa [pow_two] using e
lemma lower: centerDeriv F=0:=by
 have h:=MatrixCenter.ground_project (N:=2) (by decide) Mfull
 rw [MatrixCenter.lower,mul_eq_zero] at h
 exact h.resolve_left (by simp [MatrixCenter.scale])
lemma full_relative:Gaussian.inner Mfull F=6:=by
 change Gaussian.inner Mfull (Z Mfull)=6
 rw [quadratic,Perturbative.BargmannTransport.inner_sub_right,Frame.inner_scalarR,full_sq]
 have g:=congrArg (starRingEnd ℂ) mixed
 rw [inner_conj] at g;norm_num at g;rw [g];norm_num [map_ofNat]
lemma relative:Gaussian.inner F F=6:=by
 conv_lhs=>lhs;change Z Mfull;rw [quadratic]
 rw [Perturbative.BargmannTransport.inner_sub_left,Frame.inner_scalarL,pow_two,center_adjoint,lower,full_relative]
 simp [Gaussian.inner_coeff]
lemma expressions:Z (state 2 schurSym2)=C (1/2:ℂ)*F ∧
 Z (state 2 schurAlt2)=C (-(1/2):ℂ)*F:=by
 have c (z:ℂ):Z (C z)=C z:=by simp [Z,Traceless.project]
 constructor <;> simp only [state,schurSym2,schurAlt2,map_add,map_mul,map_pow,c,firstZ,zero_pow (by decide:0<2).ne',mul_zero,zero_add] <;> rfl
theorem opposite:Z (state 2 schurAlt2) = -Z (state 2 schurSym2):=by rw [expressions.1,expressions.2,map_neg,neg_mul]
theorem physical_gram:
 Gaussian.inner (Z (state 2 schurSym2)) (Z (state 2 schurSym2))=3/2 ∧
 Gaussian.inner (Z (state 2 schurSym2)) (Z (state 2 schurAlt2))= -(3/2) ∧
 Gaussian.inner (Z (state 2 schurAlt2)) (Z (state 2 schurAlt2))=3/2:=by
 rw [expressions.1,expressions.2]
 simp only [Frame.inner_scalarL,Frame.inner_scalarR,relative]
 norm_num [map_neg,map_div₀,map_one,map_ofNat]
end AdS5CFT4.Protected.WickReal.TwoBox
#print axioms AdS5CFT4.Protected.WickReal.TwoBox.physical_gram
