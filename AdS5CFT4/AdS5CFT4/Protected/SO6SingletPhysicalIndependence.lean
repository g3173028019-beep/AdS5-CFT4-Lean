import AdS5CFT4.Protected.SO6SingletWitnessUnits
/-! Physical four-state independence from actual trace-free matrix
evaluations. Two diagonal witnesses separate total A+B from C+E;
two disjoint and two noncommuting flavor witnesses distinguish each
invariant separately. This avoids any assumed finite-rank trace basis. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix Finset
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]

lemma witness_one(a b:ι)(ab:a≠b):
 evalTwo (dPair a b) 0 A=2 ∧ evalTwo (dPair a b) 0 B=2 ∧
 evalTwo (dPair a b) 0 C2=4 ∧ evalTwo (dPair a b) 0 E2=4:=by
 have H:=actual_two_matrix_values (dPair a b) 0
 norm_num [dPair_square a b ab,pPair_square a b ab,pPair_trace] at H
 exact H

lemma witness_sum(a b c d:ι)(ab:a≠b)(ac:a≠c)(ad:a≠d)(bc:b≠c)(bd:b≠d)(cd:c≠d):
 let X:=dPair a b+dPair c d
 evalTwo X 0 A=4 ∧ evalTwo X 0 B=4 ∧ evalTwo X 0 C2=16 ∧ evalTwo X 0 E2=16:=by
 dsimp
 have H:=actual_two_matrix_values (dPair a b+dPair c d) 0
 norm_num [disjoint_diff_square a b c d ab ac ad bc bd cd,
   disjoint_proj_square a b c d ab ac ad bc bd cd,Matrix.trace_add,pPair_trace] at H
 exact H

lemma witness_disjoint(a b c d:ι)(ab:a≠b)(ac:a≠c)(ad:a≠d)(bc:b≠c)(bd:b≠d)(cd:c≠d):
 let X:=dPair a b
 let Y:=dPair c d
 evalTwo X Y A=4 ∧ evalTwo X Y B=4 ∧ evalTwo X Y C2=16 ∧ evalTwo X Y E2=8:=by
 dsimp
 have H:=actual_two_matrix_values (dPair a b) (dPair c d)
 norm_num [dPair_square a b ab,dPair_square c d cd,pPair_square a b ab,pPair_square c d cd,
   dPair_disjoint a b c d ac ad bc bd,pPair_disjoint a b c d ac ad bc bd,pPair_trace] at H
 exact H

lemma witness_noncommuting(a b:ι)(ab:a≠b):
 let X:=dPair a b
 let Y:=sPair a b
 evalTwo X Y A=8 ∧ evalTwo X Y B=0 ∧ evalTwo X Y C2=16 ∧ evalTwo X Y E2=8:=by
 dsimp
 have H:=actual_two_matrix_values (dPair a b) (sPair a b)
 norm_num [dPair_square a b ab,sPair_square a b ab,pPair_square a b ab,
   dsPair a b ab,rPair_square a b ab,rPair_trace a b ab,pPair_trace,Matrix.trace_neg] at H
 exact H

theorem independent_four_colors(a b c d:ι)(ab:a≠b)(ac:a≠c)(ad:a≠d)(bc:b≠c)(bd:b≠d)(cd:c≠d)
 (α β γ δ:ℂ)
 (H:∀φ:P ι→+*ℂ,(∀s:F,φ (AdS5CFT4.Perturbative.SO6.Gauss.field s).trace=0)→
   α*φ A+β*φ B+γ*φ C2+δ*φ E2=0):
 α=0∧β=0∧γ=0∧δ=0:=by
 have H1:=H (evalTwo (dPair a b) 0)
   (eval_two_tracefree _ _ (dPair_trace _ _) (by simp))
 have H2:=H (evalTwo (dPair a b+dPair c d) 0)
   (eval_two_tracefree _ _ (by simp [Matrix.trace_add,dPair_trace]) (by simp))
 have H3:=H (evalTwo (dPair a b) (dPair c d))
   (eval_two_tracefree _ _ (dPair_trace _ _) (dPair_trace _ _))
 have H4:=H (evalTwo (dPair a b) (sPair a b))
   (eval_two_tracefree _ _ (dPair_trace _ _) (sPair_trace _ _ ab))
 obtain ⟨a1,b1,c1,d1⟩:=witness_one a b ab
 rw [a1,b1,c1,d1] at H1
 obtain ⟨a2,b2,c2,d2⟩:=witness_sum a b c d ab ac ad bc bd cd
 rw [a2,b2,c2,d2] at H2
 obtain ⟨a3,b3,c3,d3⟩:=witness_disjoint a b c d ab ac ad bc bd cd
 rw [a3,b3,c3,d3] at H3
 obtain ⟨a4,b4,c4,d4⟩:=witness_noncommuting a b ab
 rw [a4,b4,c4,d4] at H4
 have D:δ=0:=by linear_combination (H2-H3)/8
 have C:γ=0:=by linear_combination (H3-2*H1)/8
 have A0:α=0:=by linear_combination (H4-H3+4*H1-H2)/8
 have B0:β=0:=by
   rw [A0,C,D] at H1
   linear_combination H1/2
 exact ⟨A0,B0,C,D⟩

theorem actual_rank_ge_four(N:ℕ)(h:4≤N)(α β γ δ:ℂ)
 (H:∀φ:P (Fin N)→+*ℂ,(∀s:F,φ (AdS5CFT4.Perturbative.SO6.Gauss.field s).trace=0)→
   α*φ A+β*φ B+γ*φ C2+δ*φ E2=0):
 α=0∧β=0∧γ=0∧δ=0:=by
 let a:Fin N:=⟨0,by omega⟩
 let b:Fin N:=⟨1,by omega⟩
 let c:Fin N:=⟨2,by omega⟩
 let d:Fin N:=⟨3,by omega⟩
 apply independent_four_colors a b c d _ _ _ _ _ _ α β γ δ H
 all_goals intro E;have V:=congrArg Fin.val E;simp [a,b,c,d] at V

#print axioms independent_four_colors
#print axioms actual_rank_ge_four
end AdS5CFT4.Protected.SixSinglet
