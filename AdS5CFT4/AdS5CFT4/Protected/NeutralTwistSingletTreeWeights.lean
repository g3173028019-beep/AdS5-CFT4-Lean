import AdS5CFT4.Protected.NeutralTwistMixedNormalization
import AdS5CFT4.Protected.NeutralTwistActualGauss
/-! At a given even ordinary singlet spin ell≥4, the three
different long mothers contribute different positive spectral
weights. Sum these from the actual charged tree source,
with the actual Ward family factors and fixed mixed-source
conversion; the result equals the full free Wick leading
singlet weight, not a guessed assignment of bare eigenvectors. -/
noncomputable section
namespace AdS5CFT4.Protected.NeutralTwist
open AdS5CFT4.Protected.HighSpin.FiniteOPE (treeA)

def treeTwoStep(j:ℕ):ℝ:=((j:ℝ)+1)*(j+2)/(4*(2*j+1)*(2*j+3))

lemma tree_factorial(j:ℕ):treeA j=2*(j.factorial:ℝ)^2/((2*j).factorial:ℝ):=by
 unfold treeA
 have H:((2*j).choose j:ℝ)*(j.factorial:ℝ)^2=((2*j).factorial:ℝ):=by
  simpa [pow_two,show 2*j-j=j by omega,mul_assoc] using
     (show ((2*j).choose j:ℝ)*(j.factorial:ℝ)*((2*j-j).factorial:ℝ)=((2*j).factorial:ℝ) by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (show j≤2*j by omega)))
 have C:0<((2*j).choose j:ℝ):=by exact_mod_cast (Nat.choose_pos (show j≤2*j by omega))
 field_simp [C.ne',show ((2*j).factorial:ℝ)≠0 by positivity]
 linear_combination -H

lemma tree_next(j:ℕ):
 treeA (j+1)=treeA j*((j:ℝ)+1)/(2*(2*j+1)):=by
 rw [tree_factorial,tree_factorial,show 2*(j+1)=2*j+1+1 by omega,
  Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]
 push_cast
 field_simp [show ((2*j).factorial:ℝ)≠0 by positivity,show (2*(j:ℝ)+1)≠0 by positivity,
   show (2*(j:ℝ)+1+1)≠0 by positivity]
 ring

lemma actual_tree_two_step(j:ℕ):
 treeA (j+2)=treeA j*treeTwoStep j:=by
 rw [show j+2=j+1+1 by omega,tree_next,tree_next]
 unfold treeTwoStep
 push_cast
 field_simp [show 2*(j:ℝ)+1≠0 by positivity,show 2*((j:ℝ)+1)+1≠0 by positivity,
   show 2*(j:ℝ)+3≠0 by positivity]
 ring

/-- n=ell−4. The result is true before the even projection;
physical Bose symmetry selects even ell. The three terms use
mother spins ell, ell−2, ell−4, respectively. -/
theorem all_three_tree_weights(n:ℕ):
 4*(treeA (n+6)+treeA (n+4)*singletMiddle ((n:ℝ)+3)+
   treeA (n+2)*singletTop ((n:ℝ)+1))=(2/3)*treeA (n+4):=by
 rw [show n+6=(n+4)+2 by omega,actual_tree_two_step (n+4),
     show n+4=(n+2)+2 by omega,actual_tree_two_step (n+2)]
 unfold treeTwoStep singletMiddle singletTop
 push_cast
 field_simp
 ring

theorem low_spin_zero_tree:4*treeA 2=(2/3)*treeA 0:=by norm_num [treeA,Nat.choose]
theorem low_spin_two_missing:
 (2/3)*treeA 2-4*(treeA 4+treeA 2*singletMiddle 1)=2/45:=by
 norm_num [treeA,Nat.choose,singletMiddle]

#print axioms all_three_tree_weights
#print axioms low_spin_two_missing
end AdS5CFT4.Protected.NeutralTwist
