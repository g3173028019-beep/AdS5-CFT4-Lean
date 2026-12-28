import AdS5CFT4.SUSY.PPWaveKSEConnection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
/-! Actual Penrose Brinkmann metric and torsion-free null
Cartan frame in source coordinates. F5 rescaled to lam=μ/2.
The source plus-null branch is metric 2du dv−4lam² x²du²+dx².
No spin-connection coefficient is fitted from KSE. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators
structure Tangent where
 u:ℝ
 v:ℝ
 z:Trans→ℝ
def sqX(x:Trans→ℝ):ℝ:=∑i,x i^2
def ep(lam:ℝ)(x:Trans→ℝ)(X:Tangent):ℝ:=X.v-2*lam^2*sqX x*X.u
def em(X:Tangent):ℝ:=X.u
def et(i:Trans)(X:Tangent):ℝ:=X.z i
def metric(lam:ℝ)(x:Trans→ℝ)(X Y:Tangent):ℝ:=ep lam x X*em Y+em X*ep lam x Y+∑i,et i X*et i Y
theorem actual_metric(lam:ℝ)(x:Trans→ℝ)(X Y:Tangent):
 metric lam x X Y=X.v*Y.u+X.u*Y.v-4*lam^2*sqX x*X.u*Y.u+∑i,X.z i*Y.z i:=by
 unfold metric ep em et
 ring
def shift(x:Trans→ℝ)(X:Tangent)(t:ℝ):Trans→ℝ:=fun i=>x i+t*X.z i
lemma sqX_deriv(x:Trans→ℝ)(X:Tangent):
 HasDerivAt (fun t=>sqX (shift x X t)) (2*∑i,x i*X.z i) 0:=by
 unfold sqX shift
 rw [Finset.mul_sum]
 apply HasDerivAt.fun_sum
 intro i hi
 have H:HasDerivAt (fun t:ℝ=>x i+t*X.z i) (X.z i) 0:=by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (X.z i)).const_add (x i)
 convert H.pow 2 using 1
 simp <;>ring
theorem ep_deriv(lam:ℝ)(x:Trans→ℝ)(X Y:Tangent):
 HasDerivAt (fun t=>ep lam (shift x X t) Y) (-4*lam^2*(∑i,x i*X.z i)*Y.u) 0:=by
 unfold ep
 have H:=((sqX_deriv x X).const_mul (2*lam^2)).mul_const Y.u
 convert (H.neg.const_add Y.v) using 1
 ring
def dePlus(lam:ℝ)(x:Trans→ℝ)(X Y:Tangent):ℝ:=
 -4*lam^2*(∑i,x i*X.z i)*Y.u+4*lam^2*(∑i,x i*Y.z i)*X.u
def omegaPlus(lam:ℝ)(x:Trans→ℝ)(i:Trans)(X:Tangent):ℝ:= -4*lam^2*x i*X.u
def omegaTrans(lam:ℝ)(x:Trans→ℝ)(i:Trans)(X:Tangent):ℝ:= -omegaPlus lam x i X
theorem true_torsion_plus(lam:ℝ)(x:Trans→ℝ)(X Y:Tangent):
 dePlus lam x X Y+∑i, (omegaPlus lam x i X*et i Y-omegaPlus lam x i Y*et i X)=0:=by
 unfold dePlus omegaPlus et
 rw [Finset.sum_sub_distrib]
 simp_rw [show ∀i:Trans,-4*lam^2*x i*X.u*Y.z i=(-4*lam^2*X.u)*(x i*Y.z i) by intro i;ring,
  show ∀i:Trans,-4*lam^2*x i*Y.u*X.z i=(-4*lam^2*Y.u)*(x i*X.z i) by intro i;ring,
  ←Finset.mul_sum]
 ring
theorem true_torsion_trans(lam:ℝ)(x:Trans→ℝ)(i:Trans)(X Y:Tangent):
 omegaTrans lam x i X*em Y-omegaTrans lam x i Y*em X=0:=by
 unfold omegaTrans omegaPlus em
 ring
theorem metric_compat_pair(lam:ℝ)(x:Trans→ℝ)(i:Trans)(X:Tangent):
 omegaPlus lam x i X+omegaTrans lam x i X=0:=by simp [omegaTrans]
def spinCartan(lam:ℝ)(x:Trans→ℝ)(X:Tangent):M32:=
 (1/4:ℂ) • ∑i,((omegaPlus lam x i X:ℂ) • (Lplus*Tr i)+
                     (omegaTrans lam x i X:ℂ) • (Tr i*Lplus))
theorem actual_spinCartan(lam:ℝ)(x:Trans→ℝ)(X:Tangent):
 spinCartan lam x X=∑i,((X.u:ℂ)*(x i:ℂ)) • gravK lam i:=by
 unfold spinCartan omegaTrans omegaPlus gravK K
 simp_rw [show ∀i:Trans,Tr i*Lplus= -(Lplus*Tr i) by intro i;rw [plus_tr i,neg_neg]]
 push_cast
 simp only [smul_neg,neg_smul,Finset.smul_sum,smul_add,smul_smul]
 apply Finset.sum_congr rfl
 intro i hi
 module
#print axioms actual_metric
#print axioms ep_deriv
#print axioms true_torsion_plus
#print axioms actual_spinCartan
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
