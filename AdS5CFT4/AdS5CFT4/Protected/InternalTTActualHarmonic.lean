import AdS5CFT4.Protected.InternalTTTensorHessian
/-! The true nonzero lowest internal tensor harmonic: symmetric,
traceless, transverse and rough-Laplacian −10/L². It is
a pure internal metric fluctuation, not a scalar harmonic
times the internal trace or an external graviton. All statements
hold in the original physical S5 stereographic chart. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm

def tensorTrace(L:ℝ)(y:Chart):ℂ:=∑i:Idx,∑j:Idx,inverse L i j y*tensor i j y
def tensorDiv(L:ℝ)(k:Idx)(y:Chart):ℂ:=∑i:Idx,∑j:Idx,inverse L i j y*covTensor L i j k y

lemma tensor_symm(i j:Idx)(y:Chart):tensor i j y=tensor j i y:=by unfold tensor;ring

theorem true_tensor_trace(L:ℝ)(y:Chart):tensorTrace L y=0:=by
 unfold tensorTrace
 have E(i:Idx):(∑j:Idx,inverse L i j y*tensor i j y)=
  (denominator y^2/(4*(L:ℂ)^2))*(omega i y*omega i y):=by
   rw [sum_eq_single i]
   · simp [inverse,tensor]
   · intro j _ ne;simp [inverse,delta,Ne.symm ne]
   · simp
 simp_rw [E,←mul_sum,omega_null,mul_zero]

theorem true_tensor_div{L:ℝ}(hL:0<L)(k:Idx)(y:Chart):tensorDiv L k y=0:=by
 unfold tensorDiv
 have E(i:Idx):(∑j:Idx,inverse L i j y*covTensor L i j k y)=
   (denominator y^2/(4*(L:ℂ)^2))*covTensor L i i k y:=by
   rw [sum_eq_single i]
   · simp [inverse]
   · intro j _ ne;simp [inverse,delta,Ne.symm ne]
   · simp
 simp_rw [E,←mul_sum,actual_tensor_cov,actual_covOmega hL,dOmega_diag,zero_mul,zero_add,mul_comm (omega _ _)]
 rw [dOmega_omega,mul_zero]

theorem actual_complete_k2_harmonic{L:ℝ}(hL:0<L):
 tensor 2 2 (AdS5CFT4.Moduli.IIB.RR.coordE 0)=1∧
 ∀y:Chart,tensorTrace L y=0∧(∀i:Idx,tensorDiv L i y=0)∧
  (∀i j:Idx,tensor i j y=tensor j i y∧tensorRough L i j y= -(10/(L:ℂ)^2)*tensor i j y):=by
 exact ⟨tensor_nonzero,fun y=>⟨true_tensor_trace L y,fun i=>true_tensor_div hL i y,
   fun i j=>⟨tensor_symm i j y,actual_rough_tensor hL i j y⟩⟩⟩

#print axioms actual_complete_k2_harmonic
end AdS5CFT4.Protected.KK.InternalTT
