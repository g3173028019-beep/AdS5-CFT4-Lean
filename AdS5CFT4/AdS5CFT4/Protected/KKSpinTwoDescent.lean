import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
/-! Recovery of the selected free spin-(1,1) two-gluon descendant.
The two even nilpotent source directions correspond to two Q's
and two Qbar's, with the indicated self-dual/anti-self-dual linearized
field-strength letters as the free SUSY input. The actual color trace
is evaluated on mutually commuting traceless SU(3) directions;
its nonzero mixed derivative excludes a vanishing color projection.
This is not a construction of the complete interacting multiplet. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.Shear
open Real Matrix Finset
def scalarColor:Matrix (Fin 3) (Fin 3) ℝ:=diagonal ![1,1,-2]
def gluonColor:Matrix (Fin 3) (Fin 3) ℝ:=diagonal ![1,-1,0]
lemma su3_traces:scalarColor.trace=0 ∧ gluonColor.trace=0:=by
 norm_num [scalarColor,gluonColor,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_three]
def colorTrace(k:ℕ)(s t:ℝ):ℝ:=((scalarColor+s • gluonColor+t • gluonColor)^(k+2)).trace
theorem real_trace(k:ℕ)(s t:ℝ):colorTrace k s t=(1+s+t)^(k+2)+(1-s-t)^(k+2)+(-2:ℝ)^(k+2):=by
 have h:scalarColor+s • gluonColor+t • gluonColor=diagonal ![1+s+t,1-s-t,-2]:=by
   ext i j;fin_cases i<;>fin_cases j<;>simp [scalarColor,gluonColor,Matrix.smul_apply,Matrix.add_apply,Matrix.diagonal_apply] <;>ring
 rw [colorTrace,h,diagonal_pow]
 simp [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_three,Pi.pow_apply]
lemma first_source(k:ℕ)(s t:ℝ):
 HasDerivAt (fun u=>colorTrace k u t)
 (((k:ℝ)+2)*((1+s+t)^(k+1)-(1-s-t)^(k+1))) s:=by
 simp_rw [real_trace]
 have a:=(((hasDerivAt_id' s).const_add (1:ℝ)).add_const t).pow (k+2)
 have b:=(((hasDerivAt_id' s).const_sub (1:ℝ)).sub_const t).pow (k+2)
 convert ((a.add b).add_const ((-2:ℝ)^(k+2))) using 1<;>simp only [show k+2-1=k+1 by omega,Nat.cast_add,Nat.cast_ofNat,one_mul,neg_mul] <;>ring
theorem mixed_color(k:ℕ):
 deriv (fun t=>deriv (fun s=>colorTrace k s t) 0) 0=2*((k:ℝ)+1)*(k+2):=by
 simp_rw [(first_source k 0 _).deriv,add_zero,sub_zero]
 have a:=((hasDerivAt_id' (0:ℝ)).const_add 1).pow (k+1)
 have b:=((hasDerivAt_id' (0:ℝ)).const_sub 1).pow (k+1)
 have c:=((a.sub b).const_mul ((k:ℝ)+2))
 convert c.deriv using 1 <;> try (simp; ring)
end AdS5CFT4.Protected.KK.Shear
#print axioms AdS5CFT4.Protected.KK.Shear.mixed_color
