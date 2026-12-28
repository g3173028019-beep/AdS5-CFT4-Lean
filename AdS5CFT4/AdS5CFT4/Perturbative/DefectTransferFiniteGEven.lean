import AdS5CFT4.Perturbative.DefectTransferSourceBinding
import AdS5CFT4.Perturbative.BETHEFiniteGPairedBlocks

/-! Actual rational part of the proposed finite-g SU2 defect
two-magnon asymptotic one-point source (1704.07386 Eq.14,15)
for arbitrary *even* chain length and nonzero positive paired
rapidity on the physical chart. All factors are the literal
complex transfer, real Baxter roots and actual full-BES paired
Gaudin ratio. This does not posit an exact finite-volume or all-g
defect flux factor. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTransfer
open Real Complex Finset BetheFiniteG MagnonRep BES

theorem imaginary_even(g a:ℝ)(G:g≠0)(n:ℕ):
    I^(2*n)*(g:ℂ)^(2*n)*(xImag g a)^(2*n)=
      (rad (g^2) a:ℂ)^(2*n):=by
  have H:I^2*(g:ℂ)^2*(xImag g a)^2=(rad (g^2) a:ℂ)^2:=by
    unfold xImag
    push_cast
    have S:((signedRad g a:ℝ):ℂ)^2=(rad (g^2) a:ℂ)^2:=by
      unfold signedRad
      split <;> push_cast <;> ring
    rw [mul_pow,div_pow,I_sq]
    field_simp [Complex.ofReal_ne_zero.mpr G]
    exact S
  rw [pow_mul,pow_mul,pow_mul,pow_mul,←mul_pow,←mul_pow,H]

def realEvenTerm(k n:ℕ)(g u:ℝ)(j:ℕ):ℝ:=
  (rad (g^2) (aSite k j))^(2*n)*(u^2+(k:ℝ)^2/4)^2/
    ((u^2+(aSite k j-1/2)^2)*(u^2+(aSite k j+1/2)^2))

def literalEvenTerm(k n:ℕ)(g u:ℝ)(j:ℕ):ℂ:=
  I^(2*n)*(g:ℂ)^(2*n)*(xImag g (aSite k j))^(2*n)*
    (QImag (u^2) ((k:ℝ)/2)*QImag (u^2) (-(k:ℝ)/2))/
    (QImag (u^2) (aSite k j-1/2)*QImag (u^2) (aSite k j+1/2))

theorem literal_even_term(k n:ℕ)(g u:ℝ)(G:0<g)(j:ℕ):
    literalEvenTerm k n g u j=(realEvenTerm k n g u j:ℂ):=by
  unfold literalEvenTerm realEvenTerm
  rw [imaginary_even g (aSite k j) G.ne']
  simp_rw [QImag_exact]
  push_cast
  simp only [neg_mul_neg,neg_sq]
  ring

theorem real_even_term_positive(k n:ℕ)(g u:ℝ)(G:0<g)(U:u≠0)(j:ℕ):
    0<realEvenTerm k n g u j:=by
  have H:0<rad (g^2) (aSite k j):=G.trans_le (rad_ge_g g _ G)
  have V:0<u^2:=sq_pos_of_ne_zero U
  unfold realEvenTerm
  positivity

def literalEvenTransfer(k n:ℕ)(g u:ℝ):ℂ:=∑j∈range k,literalEvenTerm k n g u j
def realEvenTransfer(k n:ℕ)(g u:ℝ):ℝ:=∑j∈range k,realEvenTerm k n g u j

theorem literal_even_transfer(k n:ℕ)(g u:ℝ)(G:0<g):
    literalEvenTransfer k n g u=(realEvenTransfer k n g u:ℂ):=by
  unfold literalEvenTransfer realEvenTransfer
  rw [Complex.ofReal_sum]
  exact sum_congr rfl (fun j _=>literal_even_term k n g u G j)

theorem real_transfer_positive(k n:ℕ)(K:0<k)(g u:ℝ)(G:0<g)(U:u≠0):
    0<realEvenTransfer k n g u:=by
  unfold realEvenTransfer
  exact Finset.sum_pos (fun j _=>real_even_term_positive k n g u G U j)
    ⟨0,mem_range.mpr K⟩

theorem positive_Qfactor(k:ℕ)(u:ℝ)(U:u≠0):0<Real.sqrt (Qratio (u^2) k):=by
  have V:0<u^2:=sq_pos_of_ne_zero U
  unfold Qratio
  exact Real.sqrt_pos.mpr (by positivity)

def finiteGRational(k n:ℕ)(g p:ℝ)(S:Real.sin (p/2)≠0)(T:Real.sin (-p/2)≠0):ℂ:=
  literalEvenTransfer k n g (rapidity g p)*
    (Real.sqrt (Qratio (rapidity g p^2) k):ℂ)*
    (Real.sqrt (pairedPlus g p (2*n) S T/pairedMinus g p (2*n) S T):ℂ)

theorem finiteg_rational_positive {g G p:ℝ}(H:|g| ≤ G)(P:p∈pairChart G)(P0:0<p)
    (G0:0<g)(k n:ℕ)(K:0<k)(L:totalCap g<((2*n:ℕ):ℝ))
    (S:Real.sin (p/2)≠0)(T:Real.sin (-p/2)≠0):
    ∃ r:ℝ,0<r ∧ finiteGRational k n g p S T=(r:ℂ):=by
  have R:p≤1:=(le_abs_self _).trans ((pairChart_closed_bound P).trans (radius_le_one ((abs_nonneg g).trans H)))
  have U:0<rapidity g p:=positive_rapidity P0 R
  have V:=actual_paired_positive_ratio H P P0 (2*n) L S T
  refine ⟨realEvenTransfer k n g (rapidity g p)*Real.sqrt (Qratio (rapidity g p^2) k)*
    Real.sqrt (pairedPlus g p (2*n) S T/pairedMinus g p (2*n) S T),?_,?_⟩
  · exact mul_pos (mul_pos (real_transfer_positive k n K g _ G0 U.ne')
      (positive_Qfactor k _ U.ne')) (Real.sqrt_pos.mpr V.2)
  · unfold finiteGRational
    rw [literal_even_transfer k n g _ G0]
    push_cast
    rfl

#print axioms imaginary_even
#print axioms literal_even_transfer
#print axioms finiteg_rational_positive
end AdS5CFT4.Perturbative.DefectTransfer
