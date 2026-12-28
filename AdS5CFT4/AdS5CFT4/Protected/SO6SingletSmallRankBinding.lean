import AdS5CFT4.Protected.SO6SingletSmallRankWitness
import AdS5CFT4.Protected.SO6SingletSmallRankQuotient
/-! Bind the explicitly descended real coefficient maps to
the literal original fields and prove their full kernels.
The complexification is the original holomorphic trace
polynomial on arbitrary traceless complex matrices. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet.SmallRank
open Matrix Finset
variable {n:ℕ}
def original(v:Fin 4→ℝ)(X:Fields n):ℂ:=
 (v 0:ℂ)*A X+(v 1:ℂ)*B X+(v 2:ℂ)*C2 X+(v 3:ℂ)*E X
def physical2(v:Fin 2→ℝ)(X:Fields 2):ℂ:=(v 0:ℂ)*C2 X+(v 1:ℂ)*E X
def physical3(v:Fin 3→ℝ)(X:Fields 3):ℂ:=(v 0:ℂ)*A X+(v 1:ℂ)*C2 X+(v 2:ℂ)*E X

theorem actual_quotient2(v:Fin 4→ℝ)(X:Fields 2)(hx:∀s,(X s).trace=0):
 original v X=physical2 (R2.mulVec v) X:=by
 unfold original physical2
 rw [actual_rank2_coordinate X hx]
 simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,R2]
 push_cast;ring <;>simp

theorem actual_quotient3(v:Fin 4→ℝ)(X:Fields 3)(hx:∀s,(X s).trace=0):
 original v X=physical3 (R3.mulVec v) X:=by
 unfold original physical3
 rw [actual_rank3_coordinate X hx]
 simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,R3]
 push_cast;ring <;>simp

theorem full_kernel2(v:Fin 4→ℝ):
 (∀X:Fields 2,(∀s,(X s).trace=0) → original v X=0)↔R2.mulVec v=0:=by
 constructor
 · intro P
   have Q:=independent2 ((R2.mulVec v 0:ℝ):ℂ) ((R2.mulVec v 1:ℝ):ℂ)
     (fun X h=>by have J:=P X h;rw [actual_quotient2 v X h] at J;exact J)
   funext i;fin_cases i
   · exact_mod_cast Q.1
   · exact_mod_cast Q.2
 · intro P X h
   rw [actual_quotient2 v X h,P];simp [physical2]

theorem full_kernel3(v:Fin 4→ℝ):
 (∀X:Fields 3,(∀s,(X s).trace=0) → original v X=0)↔R3.mulVec v=0:=by
 constructor
 · intro P
   have Q:=independent3 ((R3.mulVec v 0:ℝ):ℂ) ((R3.mulVec v 1:ℝ):ℂ)
     ((R3.mulVec v 2:ℝ):ℂ)
     (fun X h=>by have J:=P X h;rw [actual_quotient3 v X h] at J;exact J)
   funext i;fin_cases i
   · exact_mod_cast Q.1
   · exact_mod_cast Q.2.1
   · exact_mod_cast Q.2.2
 · intro P X h
   rw [actual_quotient3 v X h,P];simp [physical3]

#print axioms full_kernel2
#print axioms full_kernel3
end AdS5CFT4.Protected.SixSinglet.SmallRank
