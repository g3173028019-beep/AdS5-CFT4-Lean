import AdS5CFT4.Protected.TwistTwoFiniteWeights
/-! Exact normalization of the physical first derivative of each
actual Gauss block and finite OPE square. No loss of the block
weight derivative is allowed. The candidate harmonic closed
ratio is merely a trial at this stage; its finite-row identity
is proved by the independent telescoping sums in the next leaf. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open Finset
open AdS5CFT4.Perturbative.TwistTwoOPE (actual_tree_weight even_index_sum)

lemma harmonic1_add(a b:ℕ):harmonic1 (a+b)=harmonic1 a+lWeight a b:=by
 induction b with
 | zero=>simp
 | succ b ih=>
   rw [show a+(b+1)=a+b+1 by omega,harmonic1_next,ih,l_next]
   push_cast
   ring

lemma coeff_log_shift(j n:ℕ):
 coeffLog ((j:ℝ)+1) n=2*(lWeight j n-lWeight (2*j+1) n):=by
 unfold coeffLog stepLog lWeight
 rw [←sum_sub_distrib,mul_sum]
 apply sum_congr rfl;intro i _
 push_cast
 ring

theorem coeff_log_physical(m j:ℕ)(h:j ≤ m):
 coeffLog ((j:ℝ)+1) (m-j)=
 2*(harmonic1 (2*j)-harmonic1 j+1/(2*(j:ℝ)+1)-lWeight m (j+1)):=by
 rw [coeff_log_shift]
 have A:=harmonic1_add j (m-j)
 rw [Nat.add_sub_of_le h] at A
 have B:=harmonic1_add (2*j+1) (m-j)
 rw [show 2*j+1+(m-j)=m+(j+1) by omega,harmonic1_add m (j+1),harmonic1_next (2*j)] at B
 push_cast at B
 linarith

theorem actual_single_finite_trial(m j:ℕ)(h:j ≤ m):
 treeA j*(2*predictedRatio j*block ((j:ℝ)+1) (m-j)+
   weightDerivative ((j:ℝ)+1) (2*harmonic1 j) (m-j))= -4*finiteAtom m j:=by
 unfold weightDerivative
 change treeA j*(2*predictedRatio j*block ((j:ℝ)+1) (m-j)+
    2*harmonic1 j*block ((j:ℝ)+1) (m-j)*coeffLog ((j:ℝ)+1) (m-j))=_
 calc _=(treeA j*block ((j:ℝ)+1) (m-j))*
      (2*predictedRatio j+2*harmonic1 j*coeffLog ((j:ℝ)+1) (m-j)):=by ring
      _=_:=by
       rw [actual_tree_weight m j h,←w_is_legendre m j h,coeff_log_physical m j h]
       unfold finiteAtom predictedRatio
       rw [slope_exact]
       ring

theorem physical_trial_even_projection(m:ℕ):
 finiteRow (fun r=>predictedRatio (2*r)) m=
 -4*(∑j∈range (m+1),if Even j then finiteAtom m j else 0):=by
 let F(j:ℕ):ℝ:=treeA j*(2*predictedRatio j*block ((j:ℝ)+1) (m-j)+
   weightDerivative ((j:ℝ)+1) (2*harmonic1 j) (m-j))
 have T:finiteRow (fun r=>predictedRatio (2*r)) m=
   ∑r∈range (m+1),if 2*r ≤ m then F (2*r) else 0:=by
    unfold finiteRow F
    apply sum_congr rfl
    intro r _
    push_cast
    rfl
 rw [T,even_index_sum m F,mul_sum]
 apply sum_congr rfl;intro j hj
 by_cases H:Even j
 · simp only [H,if_true]
   exact actual_single_finite_trial m j (Nat.le_of_lt_succ (mem_range.mp hj))
 · simp [H]

#print axioms actual_single_finite_trial
#print axioms physical_trial_even_projection
end AdS5CFT4.Protected.HighSpin.FiniteOPE
