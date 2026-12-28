import AdS5CFT4.SUSY.FujikawaClifford
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Genuine heat evolution in the actual constant spin
curvature of the selected two-plane background, not an
ungraded supertrace imported from a massive 10d multiplet.
The standard Lichnerowicz identity has curvature contraction
½ γ_i γ_j [D_i,D_j], checked independently for arbitrary
smooth gauge fields in Gauge.BackgroundDiracSquare.
Here its selected coefficient and its diagonal heat evolution
are explicitly evaluated in the BPST Weyl frame.
-/
noncomputable section
open scoped Matrix
namespace AdS5CFT4.SUSY.Fujikawa
def flux(B C:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=!![0,B,0,0;-B,0,0,0;0,0,0,C;0,0,-C,0]
def curvatureSlash(B C:ℝ):SMat:=
 (1/2:ℂ) • ∑i:Fin 4,∑j:Fin 4,(Complex.I*(flux B C i j:ℂ)) • (gamma i*gamma j)
lemma anti{i j:Fin 4}(h:i≠j):gamma i*gamma j= -(gamma j*gamma i):=by
 have E:=actual_clifford i j
 rw [if_neg h] at E
 exact eq_neg_of_add_eq_zero_left E
theorem true_curvature_slash(B C:ℝ):curvatureSlash B C=spinGen B C:=by
 simp [curvatureSlash,Fin.sum_univ_four,flux,Matrix.cons_val_zero,Matrix.cons_val_one,
   Matrix.cons_val_two,Matrix.cons_val_three,Complex.ofReal_zero,mul_zero,zero_smul,
   zero_add,add_zero,Complex.ofReal_neg,anti (show (1:Fin 4)≠0 by decide),
   anti (show (3:Fin 4)≠2 by decide),mul_neg,neg_smul,smul_neg,neg_neg]
 unfold spinGen planeL planeR
 simp only [smul_smul]
 module
def spinHeat(B C s:ℝ):SMat:=Matrix.diagonal (fun i=>(Real.exp (s*spinEigen B C i):ℂ))
theorem actual_initial(B C:ℝ):spinHeat B C 0=1:=by
 ext i j;by_cases h:i=j <;>simp [spinHeat,Matrix.diagonal_apply,Matrix.one_apply,h]
theorem actual_evolution(B C s:ℝ)(i j:SpinIx):
 HasDerivAt (fun t=>(spinHeat B C t i j).re) ((spinGen B C*spinHeat B C s) i j).re s:=by
 rw [true_spin_generator,spinHeat,Matrix.diagonal_mul_diagonal]
 by_cases h:i=j
 · subst j
   simp only [spinHeat,Matrix.diagonal_apply_eq,←Complex.ofReal_mul,Complex.ofReal_re]
   simpa [mul_comm] using ((hasDerivAt_id s).mul_const (spinEigen B C i)).exp
 · simp [spinHeat,Matrix.diagonal_apply_ne _ h,hasDerivAt_const]
theorem actual_spin_semigroup(B C s t:ℝ):spinHeat B C s*spinHeat B C t=spinHeat B C (s+t):=by
 unfold spinHeat
 rw [Matrix.diagonal_mul_diagonal]
 congr 1
 funext i
 rw [←Complex.ofReal_mul,←Real.exp_add,add_mul]
def chTrace(B C s:ℝ):ℝ:=(chiral*spinHeat B C s).trace.re
theorem actual_chiral_trace(B C s:ℝ):
 chTrace B C s=4*Real.sinh (B*s)*Real.sinh (C*s):=by
 unfold chTrace spinHeat
 rw [true_chiral,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
 simp only [←Complex.ofReal_mul,←Complex.ofReal_sum,Complex.ofReal_re,Fintype.sum_sum_type,
    Fin.sum_univ_two,spinEigen,labelChir,signL,signR,sign2]
 simp only [Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one]
 norm_num [sign2,Real.sinh_eq,mul_add,mul_neg,mul_comm s B,mul_comm s C,Real.exp_add]
 ring
#print axioms true_curvature_slash
#print axioms actual_evolution
#print axioms actual_spin_semigroup
#print axioms actual_chiral_trace
end AdS5CFT4.SUSY.Fujikawa
