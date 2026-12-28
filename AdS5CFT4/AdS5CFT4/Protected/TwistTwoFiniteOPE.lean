import AdS5CFT4.Protected.TwistTwoCollinearSourceMoments
import AdS5CFT4.Protected.TwistTwoCollinearBlockDerivative
/-! Physical collinear spin normalization: after stripping the common
1/(N²−1), the charged unit external states have a_j=2/binom(2j,j)
for even j. The weight shift is δh=2 H_j a, and the square of the
unit-normalized OPE coefficient is a_j(1+2 b_j a). The source
moments and the actual block derivatives above were independent.
We use finite coefficient matching in the selected closed leading
twist sector, not interchanging a perturbation with the full OPE. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open Finset
open AdS5CFT4.SUSY.PositiveBlock (step)
abbrev block:=AdS5CFT4.SUSY.PositiveBlock.coeff

def harmonic1(j:ℕ):ℝ:=∑i∈range j,1/((i:ℝ)+1)
def harmonic2(j:ℕ):ℝ:=∑i∈range j,1/((i:ℝ)+1)^2
def treeA(j:ℕ):ℝ:=2/((2*j).choose j:ℝ)
def treeRow(m:ℕ):ℝ:=∑r∈range (m+1),(if 2*r ≤ m then treeA (2*r)*block (2*r+1) (m-2*r) else 0)

def logRow(m:ℕ):ℝ:=∑r∈range (m+1),(if 2*r ≤ m then treeA (2*r)*(2*harmonic1 (2*r))*block (2*r+1) (m-2*r) else 0)

def finiteRow(b:ℕ→ℝ)(m:ℕ):ℝ:=∑r∈range (m+1),(if 2*r ≤ m then treeA (2*r)*(2*b r*block (2*r+1) (m-2*r)+ weightDerivative (2*r+1) (2*harmonic1 (2*r)) (m-2*r)) else 0)

def measuredLog(m:ℕ):ℝ:=if m<2 then 0 else sourceMoment false (m-2)
def measuredFinite(m:ℕ):ℝ:=if m<2 then 0 else -sourceMoment true (m-2)

/-- Normalized square/hypergeometric product, including weight
derivative, of each genuine individual spin contribution. -/
theorem individual_finite_derivative (r n:ℕ)(b:ℝ):
 HasDerivAt (fun a=>treeA (2*r)*(1+2*b*a)*block ((2*r+1:ℝ)+2*harmonic1 (2*r)*a) n)
 (treeA (2*r)*(2*b*block (2*r+1) n+weightDerivative (2*r+1) (2*harmonic1 (2*r)) n)) 0:=by
 have H:0<(2*r+1:ℝ):=by positivity
 have E:=actual_weight_perturbation H (2*harmonic1 (2*r)) n
 have F:HasDerivAt (fun a:ℝ=>treeA (2*r)*(1+2*b*a)) (treeA (2*r)*(2*b)) 0:=by
  simpa using ((((hasDerivAt_id (0:ℝ)).const_mul (2*b)).const_add 1).const_mul (treeA (2*r)))
 convert F.mul E using 1
 simp only [mul_zero,add_zero,mul_one]
 ring

lemma row_even (b:ℕ→ℝ)(m:ℕ):
 finiteRow b (2*m)=∑r∈range (m+1),
 treeA (2*r)*(2*b r*block (2*r+1) (2*m-2*r)+ weightDerivative (2*r+1) (2*harmonic1 (2*r)) (2*m-2*r)):=by
 unfold finiteRow
 symm
 calc (∑r∈range (m+1),treeA (2*r)*(2*b r*block (2*r+1) (2*m-2*r)+
     weightDerivative (2*r+1) (2*harmonic1 (2*r)) (2*m-2*r)))=
     ∑r∈range (m+1),if 2*r≤2*m then treeA (2*r)*(2*b r*block (2*r+1) (2*m-2*r)+
       weightDerivative (2*r+1) (2*harmonic1 (2*r)) (2*m-2*r)) else 0:=by
       apply sum_congr rfl;intro r hr;simp only [mem_range] at hr
       rw [if_pos (by omega)]
   _=_:=by
      have sub : range (m+1) ⊆ range (2*m+1) := range_subset_range.mpr (by omega)
      apply sum_subset sub
      intro r hr hn
      simp only [mem_range] at hr hn
      rw [if_neg (by omega)]

lemma finite_diagonal(b:ℕ→ℝ)(m:ℕ):
 finiteRow b (2*m)=(∑r∈range m,treeA (2*r)*(2*b r*block (2*r+1) (2*m-2*r)+ weightDerivative (2*r+1) (2*harmonic1 (2*r)) (2*m-2*r)))+2*treeA (2*m)*b m:=by
 rw [row_even,sum_range_succ,Nat.sub_self]
 simp [AdS5CFT4.SUSY.PositiveBlock.coeff,weightDerivative,coeffLog]
 ring

theorem every_even_spin_unique (b c:ℕ→ℝ)
 (H:∀m,finiteRow b (2*m)=finiteRow c (2*m)):b=c:=by
 funext m
 induction m using Nat.strong_induction_on with
 | ind m ih=>
   have E:=H m
   rw [finite_diagonal,finite_diagonal] at E
   have J:(∑r∈range m,treeA (2*r)*(2*b r*block (2*r+1) (2*m-2*r)+
      weightDerivative (2*r+1) (2*harmonic1 (2*r)) (2*m-2*r)))=
      ∑r∈range m,treeA (2*r)*(2*c r*block (2*r+1) (2*m-2*r)+
      weightDerivative (2*r+1) (2*harmonic1 (2*r)) (2*m-2*r)):=by
     apply sum_congr rfl;intro r hr;rw [ih r (mem_range.mp hr)]
   rw [J,add_left_cancel_iff] at E
   have hp:0<treeA (2*m):=by
    unfold treeA
    have H0:0<(2*(2*m)).choose (2*m):=Nat.choose_pos (by omega)
    positivity
   exact mul_left_cancel₀ (show 2*treeA (2*m)≠0 by positivity) E

def predictedRatio(j:ℕ):ℝ:=2*harmonic1 j*(harmonic1 j-harmonic1 (2*j))-harmonic2 j

#print axioms individual_finite_derivative
#print axioms every_even_spin_unique
end AdS5CFT4.Protected.HighSpin.FiniteOPE
