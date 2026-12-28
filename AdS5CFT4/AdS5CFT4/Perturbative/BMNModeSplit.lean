import AdS5CFT4.Perturbative.BMNExactSplit
import AdS5CFT4.Perturbative.BMNTopology
/-! # Exact Fourier-mode splitting grouped by the detached vacuum length.
At finite rank, a sum of products of actual trace polynomials need not
be a linearly independent tensor basis. This is an exact operator
identity before such a choice of basis or Wick normalization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN
open Finset
set_option linter.unusedSectionVars false
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem reflect_phase (J r:ℕ) (R:r≤J) (z:ℂ) (Z:z≠0) (P:z^(J+1)=1):
    phase z (J-r:ℕ)=phase z r:=by
  have E:phase z (-(r:ℤ)-1)=phase z r:=by unfold phase;rw [show -(-(r:ℤ)-1)-1=(r:ℤ) by omega,add_comm]
  have H:=wave_period (J+1) z Z P (-(r:ℤ)-1)
  rw [show (-(r:ℤ)-1)+((J+1:ℕ):ℤ)=((J-r:ℕ):ℤ) by omega,E] at H
  exact H
theorem mode_symmetric_cut (J:ℕ) (z:ℂ) (Z:z≠0) (P:z^(J+1)=1):
    (∑ r ∈ range (J+1),MvPolynomial.C (phase z r)*forwardGap (J-r) r (nonemptyTrace:Word→Pol ι ℂ))=
    ∑ r ∈ range (J+1),MvPolynomial.C (phase z r)*forwardGap r (J-r) nonemptyTrace:=by
  rw [←sum_range_reflect (fun r=>MvPolynomial.C (phase z r)*forwardGap (J-r) r (nonemptyTrace:Word→Pol ι ℂ)) (J+1)]
  apply sum_congr rfl
  intro r R
  have H:r≤J:=by have :=mem_range.mp R;omega
  rw [show J+1-1-r=J-r by omega,show J-(J-r)=r by omega,reflect_phase J r H z Z P]
theorem actual_mode_split (J:ℕ) (z:ℂ) (Z:z≠0) (P:z^(J+1)=1):
    (nonplanarRemainder J z:Pol ι ℂ)=4*∑ r ∈ range (J+1),
      MvPolynomial.C (phase z r)*forwardGap r (J-r) nonemptyTrace:=by
  unfold nonplanarRemainder
  simp_rw [actual_split,mul_add,←mul_assoc,mul_comm (MvPolynomial.C _) (2:Pol ι ℂ),mul_assoc]
  rw [sum_add_distrib,←mul_sum,←mul_sum,mode_symmetric_cut J z Z P]
  ring

/-- Physical daughter wave for fixed detached vacuum length k, with
all input gaps and the neighboring contact differences retained. -/
def daughterCut (J k:ℕ) (z:ℂ):Pol ι ℂ:=
    ∑ r ∈ range (J+1),if k<r then MvPolynomial.C (phase z r)*
      (two (r-k) (J-r)-two (r-1-k) (J-r+1)) else 0

theorem sum_extend {S:Type*} [AddCommMonoid S] {r J:ℕ} (R:r≤J) (f:ℕ→S):
    (∑ k ∈ range r,f k)=∑ k ∈ range J,if k<r then f k else 0:=by
  have U:(range J).filter (fun k=>k<r)=range r:=by
    ext k;simp only [mem_filter,mem_range];omega
  rw [←sum_filter,U]
/-- Genuine nonempty daughter vacuum traces; k=0 contributes zero by
definition, and k=1 vanishes further only on the actual traceless slice. -/
theorem mode_split_by_length (J:ℕ) (z:ℂ) (Z:z≠0) (P:z^(J+1)=1):
    (nonplanarRemainder J z:Pol ι ℂ)=4*∑ k ∈ range J,
      nonemptyTrace (zs k)*daughterCut J k z:=by
  rw [actual_mode_split J z Z P]
  apply congrArg (fun x:Pol ι ℂ=>4*x)
  have E (r:ℕ) (R:r∈range (J+1)):
      MvPolynomial.C (phase z r)*(forwardGap r (J-r) (nonemptyTrace:Word→Pol ι ℂ))=
      ∑ k∈range J,nonemptyTrace (zs k)*
        (if k<r then MvPolynomial.C (phase z r)*
          (two (r-k) (J-r)-two (r-1-k) (J-r+1)) else 0):=by
    have H:r≤J:=by have :=mem_range.mp R;omega
    unfold forwardGap
    rw [mul_sum,sum_extend H]
    apply sum_congr rfl
    intro k _
    by_cases B:k<r
    · simp only [B,ite_true];ring
    · simp only [B,ite_false,mul_zero]
  rw [sum_congr rfl E,sum_comm]
  apply sum_congr rfl
  intro k _
  rw [daughterCut,mul_sum]
end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.mode_split_by_length
