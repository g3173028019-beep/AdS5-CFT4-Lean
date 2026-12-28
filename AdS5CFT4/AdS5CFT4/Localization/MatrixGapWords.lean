import AdS5CFT4.Localization.MatrixWords
/-! # Power-gap observables as full measured trace-word combinations
The binomial kernel is a function of the original labelled eigenvalues,
with the i=j terms kept, not an effective independent-pair model. -/
open MvPolynomial Finset MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.MatrixGapWords
open MatrixWords MatrixLoop MatrixStein MatrixVectorField MassPairs

def wgt (d l : ℕ) := (d.choose l:ℝ)*(-1)^(d-l)
def gp (N d : ℕ) : Poly N := ∑ i : Fin N,∑ j : Fin N, (X i-X j)^d

theorem gp_eval {N} (d : ℕ) (x : cartan N) : eval x (gp N d)=pair d x := by simp [gp,pair]
theorem binomial {N} (i j : Fin N) (d : ℕ) : ((X i-X j : Poly N))^d=
    ∑ l∈range (d+1),C (wgt d l)*((X i)^l*(X j)^(d-l)) := by
  rw [sub_eq_add_neg,add_pow]
  apply sum_congr rfl;intro l _
  rw [show -(X j : Poly N) = (-1)*(X j) by ring,mul_pow]
  simp [wgt];ring
theorem gp_words (N d : ℕ) : gp N d=
    ∑ l∈range (d+1),C (wgt d l)*word N [l,d-l] := by
  let f := fun (i j : Fin N) (l : ℕ) ↦(C (wgt d l) : Poly N)*(X i^l*X j^(d-l))
  calc
    gp N d=∑ i,∑ j,∑ l∈range (d+1),f i j l := by unfold gp; apply sum_congr rfl;intro i _; apply sum_congr rfl;intro j _;exact binomial i j d
    _=∑ i,∑ l∈range (d+1),∑ j,f i j l := sum_congr rfl (fun i _ ↦sum_comm)
    _=∑ l∈range (d+1),∑ i,∑ j,f i j l := sum_comm
    _=_ := by
      apply sum_congr rfl;intro l _
      simp only [f,word_cons,word_nil,mul_one,←Finset.mul_sum,T,Finset.sum_mul]

theorem moments (N d : ℕ) : P N d=∑ l∈range (d+1),wgt d l*moment N [l,d-l] := by
  have H := measured (gp N d)
  simp_rw [gp_eval] at H
  rw [show P N d=W (gp N d) from H.symm,gp_words,W_sum]
  apply sum_congr rfl;intro l _;exact W_Cmul _ _
theorem gap6 (N : ℕ) : P N 6=70*(N:ℝ)^3*((N:ℝ)^2-1) := by
  rw [moments];norm_num [Finset.sum_range_succ,wgt,Nat.choose,computed,cost,calcMoment,merges];ring
theorem gap8 (N : ℕ) : P N 8=588*(N:ℝ)^4*((N:ℝ)^2-1)+168*(N:ℝ)^2*((N:ℝ)^2-1) := by
  rw [moments];norm_num [Finset.sum_range_succ,wgt,Nat.choose,computed,cost,calcMoment,merges];ring
#print axioms gap8
end AdS5CFT4.Localization.MatrixGapWords
