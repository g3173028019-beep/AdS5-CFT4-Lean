import AdS5CFT4.Protected.ShapeTensorSpectrum
import AdS5CFT4.Protected.ShapeTensorRicci
import AdS5CFT4.Protected.IIBInternalScalarRadial
/-! Physical KK mass of the independent internal symmetric TT
shape branch (not the scalar metric trace/F5 mixture).
The covariant second jet is subject to the exact product curvature
and differentiated local TT constraints. The angular rough wave is
the actual derivative of the constructed harmonic above. This
local selected row does not claim all global internal fluctuation
multiplicities or derive the full interacting IIB action. -/
noncomputable section
namespace AdS5CFT4.Protected.ShapeTensor
open Finset Complex
open RR Ricci
def angularMatrix(q:ℕ)(x:V)(F:Frame x):H:=fun i j=>tensor q x (F.E i) (F.E j)
def shapeH(q:ℕ)(x:V)(F:Frame x)(phi:ℂ):H:=fun i j=>phi*angularMatrix q x F i j
lemma shape_sym(q:ℕ)(x:V)(F:Frame x)(phi:ℂ)(i j:T):shapeH q x F phi i j=shapeH q x F phi j i:=by
 unfold shapeH angularMatrix;rw [symmetric q x]
lemma shape_trace(q:ℕ)(x:V)(F:Frame x)(phi:ℂ):RR.trace (shapeH q x F phi)=0:=by
 unfold RR.trace shapeH angularMatrix
 rw [←mul_sum,show (∑i:T,tensor q x (F.E i) (F.E i))=ShapeTensor.trace q x F from rfl,true_trace,mul_zero]
def angularMass(q:ℕ)(L:ℝ):ℂ:=(((q:ℂ)+2)*((q:ℂ)+6))/(L:ℂ)^2
theorem original_shape_wave{L:ℝ}(hL:0<L)(q:ℕ)(x:V)(F:Frame x)(phi lapA:ℂ)(B:Bjet)
 (hB:∀a i b j,B a i b j=B a i j b)
 (div:∀i j,∑a:T,B i a a j=0)
 (dtrace:∀i j,∑a:T,B i j a a=0)
 (comm:∀a i b j,B a i b j-B i a b j=sphereCommutator L (shapeH q x F phi) a i b j)
 (actualAngular:∀i j,roughSphere B i j=(phi/(L:ℂ)^2)*rough q x F (F.E i) (F.E j))(i j:T):
 originalRow L (shapeH q x F phi) B (shapeH q x F lapA) i j=
 ((angularMass q L*phi-lapA)/2)*angularMatrix q x F i j:=by
 rw [physical_TT_row hL _ _ _ (shape_sym q x F phi) (shape_trace q x F phi) hB div dtrace comm,actualAngular,
   actual_rough_eigen q x F _ _ (F.tangent i) (F.tangent j)]
 unfold shapeH angularMatrix angularMass
 ring
def baseFrame:Frame (basis 0) where
 E i:=basis i.succ
 sphere:=by norm_num [basis,realDot,Fin.sum_univ_six]
 tangent i:=by fin_cases i <;>norm_num [basis,realDot,Fin.sum_univ_six]
 orthonormal i j:=by fin_cases i <;>fin_cases j <;>norm_num [basis,realDot,Fin.sum_univ_six]
 complete a b:=by fin_cases a <;>fin_cases b <;>norm_num [basis,Fin.sum_univ_five]
lemma base_nonzero(q:ℕ):angularMatrix q (basis 0) baseFrame 1 1=1:=by
 exact (nonzero_actual q).2.2.2
theorem physical_shape_KG{L:ℝ}(hL:0<L)(q:ℕ)(phi lapA:ℂ)(B:Bjet)
 (hB:∀a i b j,B a i b j=B a i j b)
 (div:∀i j,∑a:T,B i a a j=0)
 (dtrace:∀i j,∑a:T,B i j a a=0)
 (comm:∀a i b j,B a i b j-B i a b j=sphereCommutator L (shapeH q (basis 0) baseFrame phi) a i b j)
 (actualAngular:∀i j,roughSphere B i j=(phi/(L:ℂ)^2)*rough q (basis 0) baseFrame (baseFrame.E i) (baseFrame.E j)):
 (∀i j,originalRow L (shapeH q (basis 0) baseFrame phi) B (shapeH q (basis 0) baseFrame lapA) i j=0)↔lapA=angularMass q L*phi:=by
 constructor
 · intro E
   have A:=E 1 1
   rw [original_shape_wave hL q (basis 0) baseFrame phi lapA B hB div dtrace comm actualAngular,
    base_nonzero,mul_one,div_eq_zero_iff] at A
   rcases A with A|A
   · exact (sub_eq_zero.mp A).symm
   · norm_num at A
 · intro E i j
   rw [original_shape_wave hL q (basis 0) baseFrame phi lapA B hB div dtrace comm actualAngular,E,sub_self,zero_div,zero_mul]
open AdS5CFT4.Protected.KK.ThreeForm in
/-- Actual five-dimensional scalar source indicial branch, after the
independently derived physical shape mass m²L²=(q+2)(q+6). -/
theorem shape_dimension{L:ℝ}(hL:0<L)(q:ℕ)(d:ℝ)(hd:2≤d)
 (x:AdS5CFT4.Protected.KK.ThreeForm.Chart)(hx:0<x 4)
 (eqn:
  d5 (starFieldA L 1 (d5 (scalarForm (scalarPower d)))) x univ=
   angularMass q L*starFieldA L 0 (scalarForm (scalarPower d)) x univ):
 d=(q:ℝ)+6:=by
 have M:angularMass q L=(scalarMass (((q:ℝ)+2)/L) L:ℂ):=by
   unfold angularMass scalarMass;push_cast;field_simp [(show (L:ℂ)≠0 by exact_mod_cast hL.ne')] <;>ring
 rw [M] at eqn
 have E:=actual_scalar_indicial hL d (((q:ℝ)+2)/L) x hx eqn
 have K:L^2*scalarMass (((q:ℝ)+2)/L) L=((q:ℝ)+2)*((q:ℝ)+6):=by unfold scalarMass;field_simp [hL.ne'] <;>ring
 rw [K] at E
 have P:(d-((q:ℝ)+6))*(d+((q:ℝ)+2))=0:=by linear_combination E
 rcases mul_eq_zero.mp P with H|H <;>linarith [Nat.cast_nonneg (α:=ℝ) q]
end AdS5CFT4.Protected.ShapeTensor
#print axioms AdS5CFT4.Protected.ShapeTensor.original_shape_wave
#print axioms AdS5CFT4.Protected.ShapeTensor.physical_shape_KG
#print axioms AdS5CFT4.Protected.ShapeTensor.shape_dimension
