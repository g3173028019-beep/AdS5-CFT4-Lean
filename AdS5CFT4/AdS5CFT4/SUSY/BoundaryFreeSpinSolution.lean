import AdS5CFT4.SUSY.BoundaryFreeSpinEquation
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! Actual local projected image Green equation: express the
reflected term as a translated source outside the half-space,
with a constant right projector matrix. Then both real
coordinate derivatives are those of the previously verified
fundamental Dirac kernel. No nontrivial source hidden in the
boundary projection. -/
noncomputable section
open Matrix BigOperators
open scoped Matrix.Norms.Elementwise
namespace AdS5CFT4.SUSY.BoundaryFree
open IIBSpin
lemma spin_image_translated(x y:Fin 4→ℝ):
 spinImage x y=spinKernel (x-y)+spinKernel (x-mirror y)*Janus.B2:=by
 have E:mirror x-y=mirror (x-mirror y):=by
  funext i
  by_cases h:i=3 <;>simp [mirror,h,Pi.sub_apply] <;>ring
 rw [spinImage,E,←kernel_mirror,←mul_assoc,←mul_assoc,Janus.B2sq,one_mul]
lemma relative_update(x y:Fin 4→ℝ)(i:Fin 4)(t:ℝ):
 Function.update x i t-y=Function.update (x-y) i (t-y i):=by
 funext j
 by_cases h:j=i
 · subst j;simp
 · simp [Function.update,h,Pi.sub_apply]
theorem actual_relative_spin_derivative(x y:Fin 4→ℝ)(i:Fin 4)(h:norm4 (x-y)≠0):
 HasDerivAt (fun t=>spinKernel (Function.update x i t-y)) (spinJet (x-y) i) (x i):=by
 have D:HasDerivAt (fun t:ℝ=>t-y i) 1 (x i):=(hasDerivAt_id _).sub_const _
 have G:HasDerivAt (fun t=>spinKernel (Function.update (x-y) i t))
  (spinJet (x-y) i) (x i-y i):=by simpa only [Pi.sub_apply] using actual_spin_kernel_derivative (x-y) h i
 have H:=G.scomp (x i) D
 have E:(fun t=>spinKernel (Function.update x i t-y))=
  (fun t=>spinKernel (Function.update (x-y) i (t-y i))):=by
  funext t;rw [relative_update]
 rw [E]
 convert H using 1 <;> first | rfl | simp only [Function.comp_def,one_smul]
def rightGate:M32→L[ℝ]M32:=(mulRightLinearMap S32 ℝ Janus.B2).toContinuousLinearMap
lemma right_gate_derivative {f:ℝ→M32}{v:M32}{r:ℝ}(h:HasDerivAt f v r):
 HasDerivAt (fun t=>f t*Janus.B2) (v*Janus.B2) r:=by
 have G:HasFDerivAt rightGate rightGate (f r):=rightGate.hasFDerivAt
 have H:=G.comp_hasDerivAt r h
 exact H
theorem actual_spin_image_jet(x y:Fin 4→ℝ)(i:Fin 4)(h:norm4 (x-y)≠0)(k:norm4 (x-mirror y)≠0):
 HasDerivAt (fun t=>spinImage (Function.update x i t) y)
  (spinJet (x-y) i+spinJet (x-mirror y) i*Janus.B2) (x i):=by
 have D:= (actual_relative_spin_derivative x y i h).add
   (right_gate_derivative (actual_relative_spin_derivative x (mirror y) i k))
 have E:(fun t=>spinImage (Function.update x i t) y)=
  fun t=>spinKernel (Function.update x i t-y)+spinKernel (Function.update x i t-mirror y)*Janus.B2:=by
  funext t;exact spin_image_translated _ y
 rw [E];exact D
lemma dirac_jet_sum(q:Fin 4→ℝ)(h:norm4 q≠0):
 (∑i:Fin 4,euGamma i*spinJet q i)=0:=by
 have E:=actual_free_dirac q h
 simp_rw [(actual_spin_kernel_derivative q h _).deriv] at E
 exact E
theorem actual_image_Dirac(x y:Fin 4→ℝ)(h:norm4 (x-y)≠0)(k:norm4 (x-mirror y)≠0):
 (∑i:Fin 4,euGamma i*deriv (fun t=>spinImage (Function.update x i t) y) (x i))=0:=by
 simp_rw [(actual_spin_image_jet x y _ h k).deriv,mul_add,←mul_assoc]
 rw [Finset.sum_add_distrib,←Matrix.sum_mul,dirac_jet_sum (x-y) h,dirac_jet_sum (x-mirror y) k,zero_mul,zero_add]
#print axioms spin_image_translated
#print axioms actual_relative_spin_derivative
#print axioms actual_spin_image_jet
#print axioms actual_image_Dirac
end AdS5CFT4.SUSY.BoundaryFree
