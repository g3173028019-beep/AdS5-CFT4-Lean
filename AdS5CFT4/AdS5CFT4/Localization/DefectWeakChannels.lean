import AdS5CFT4.Localization.DefectWeakWard
import AdS5CFT4.SUSY.DefectSO5TensorProjectors
/-! Actual SO(5) action of the ordered four-point color tensor on the
reversed outgoing pair (the reflection-positive orientation).
The antisymmetric channel sign is therefore not mistaken for a
negative squared physical OPE coupling. -/
noncomputable section
open Complex Finset Matrix
namespace AdS5CFT4.Localization.DefectWeak
open AdS5CFT4.SUSY.DefectLine.SO5Tensor
abbrev V5:=Matrix (Fin 5) (Fin 5) ℂ
def δ5 (i j:Fin 5):ℂ:=if i=j then 1 else 0
def pairKernel(c x:ℝ)(i j k l:Fin 5):ℂ:=
  δ5 i j*δ5 k l+((x/(1-x))^2:ℝ)*δ5 i k*δ5 j l+(c*x^2:ℝ)*δ5 i l*δ5 j k
def act(c x:ℝ)(X:V5):V5:=fun i j↦∑k:Fin 5,∑l:Fin 5,pairKernel c x i j k l*X k l
theorem act_formula(c x:ℝ)(X:V5):
    act c x X=X.trace • (1:V5)+(((x/(1-x))^2:ℝ):ℂ)•X+((c*x^2:ℝ):ℂ)•Xᵀ:=by
  ext i j
  change (∑k:Fin 5,∑l:Fin 5,pairKernel c x i j k l*X k l)=_
  have E(k l:Fin 5):pairKernel c x i j k l*X k l=
      (if k=l then δ5 i j*X k k else 0)+
      (if k=i then if l=j then ((x/(1-x))^2:ℝ)*X i j else 0 else 0)+
      (if k=j then if l=i then (c*x^2:ℝ)*X j i else 0 else 0):=by
    unfold pairKernel δ5
    split_ifs <;>subst_vars <;>simp_all <;>ring
  simp_rw [E,sum_add_distrib]
  simp [δ5,Matrix.trace,Matrix.diag_apply,Matrix.one_apply,←mul_sum,smul_eq_mul]
theorem sing_channel(c x:ℝ)(X:V5):
    act c x (sing X)=(5+(((x/(1-x))^2:ℝ):ℂ)+((c*x^2:ℝ):ℂ))•sing X:=by
  rw [act_formula,sing_transpose,trace_sing]
  unfold sing
  module
theorem sym_channel(c x:ℝ)(X:V5):
    act c x (sym X)=((((x/(1-x))^2+c*x^2:ℝ):ℂ))•sym X:=by
  rw [act_formula,sym_transpose,trace_sym,zero_smul,zero_add]
  push_cast;module
theorem anti_channel(c x:ℝ)(X:V5):
    act c x (anti X)=((((x/(1-x))^2-c*x^2:ℝ):ℂ))•anti X:=by
  rw [act_formula,anti_transpose,trace_anti,zero_smul,zero_add]
  push_cast;module

#print axioms act_formula
#print axioms sing_channel
#print axioms sym_channel
#print axioms anti_channel
end AdS5CFT4.Localization.DefectWeak
