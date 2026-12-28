import AdS5CFT4.Protected.NeutralTwistSingletTreeWeights
import AdS5CFT4.Protected.TwistTwoFiniteWeights
/-! Distinct selected long-multiplet spectral entries at each
even ordinary singlet spin ell≥4. These are actual normalized
tree OPE weights for the original scalar external branch, not
eigenvectors in an uncomputed bare neutral operator basis. -/
noncomputable section
namespace AdS5CFT4.Protected.NeutralTwist
open AdS5CFT4.Protected.HighSpin.FiniteOPE (treeA harmonic1 harmonic1_next)

def motherWeight(n:ℕ):ℝ:=4*treeA (n+6)
def middleWeight(n:ℕ):ℝ:=4*treeA (n+4)*singletMiddle ((n:ℝ)+3)
def upperWeight(n:ℕ):ℝ:=4*treeA (n+2)*singletTop ((n:ℝ)+1)
def singletTotal(n:ℕ):ℝ:=(2/3)*treeA (n+4)

lemma treeA_pos(j:ℕ):0<treeA j:=by
 unfold treeA
 have H:0<((2*j).choose j:ℝ):=by exact_mod_cast Nat.choose_pos (show j≤2*j by omega)
 positivity

theorem measured_weights_sum(n:ℕ):
 motherWeight n+middleWeight n+upperWeight n=singletTotal n:=by
 unfold motherWeight middleWeight upperWeight singletTotal
 linear_combination all_three_tree_weights n

theorem distinct_positive_weights(n:ℕ):
 0 < motherWeight n ∧0 < middleWeight n∧0 < upperWeight n:=by
 have A:=treeA_pos (n+6);have B:=treeA_pos (n+4);have C:=treeA_pos (n+2)
 unfold motherWeight middleWeight upperWeight singletMiddle singletTop
 refine ⟨?_,?_,?_⟩ <;>positivity

theorem physical_weight_fractions(n:ℕ):
 motherWeight n/singletTotal n=
 3*((n:ℝ)+5)*(n+6)/(2*(2*n+9)*(2*n+11)) ∧
 middleWeight n/singletTotal n=
 ((n:ℝ)+4)*(n+5)/((2*n+7)*(2*n+11)) ∧
 upperWeight n/singletTotal n=
 3*((n:ℝ)+3)*(n+4)/(2*(2*n+7)*(2*n+9)):=by
 have Pos:=treeA_pos (n+4)
 have Pos2:=treeA_pos (n+2)
 constructor
 · unfold motherWeight singletTotal
   rw [show n+6=(n+4)+2 by omega,actual_tree_two_step (n+4)]
   unfold treeTwoStep
   push_cast
   field_simp [Pos.ne']
   ring
 constructor
 · unfold middleWeight singletTotal singletMiddle
   field_simp [Pos.ne']
   ring
 · unfold upperWeight singletTotal singletTop
   rw [show n+4=(n+2)+2 by omega,actual_tree_two_step (n+2)]
   unfold treeTwoStep
   push_cast
   field_simp [Pos2.ne']
   ring

lemma harmonic1_two_step(j:ℕ):harmonic1 j<harmonic1 (j+2):=by
 rw [show j+2=j+1+1 by omega,harmonic1_next,harmonic1_next]
 have H:0<(1:ℝ)/((j:ℝ)+1):=by positivity
 have K:0<(1:ℝ)/(((j+1:ℕ):ℝ)+1):=by positivity
 linarith

theorem three_distinct_mother_slopes(n:ℕ):
 4*harmonic1 (n+2)<4*harmonic1 (n+4)∧4*harmonic1 (n+4)<4*harmonic1 (n+6):=by
 constructor
 · have H:=harmonic1_two_step (n+2);linarith
 · have H:=harmonic1_two_step (n+4);linarith

#print axioms measured_weights_sum
#print axioms physical_weight_fractions
#print axioms three_distinct_mother_slopes
end AdS5CFT4.Protected.NeutralTwist
