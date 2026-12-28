import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
/-! # Actual SO(6) rational vector R-matrix with trace operator.
Unlike the previous SU(2) subsector the full six real scalar
polarizations have the nonzero metric contraction K. Every identity
below is on arbitrary literal pair/triple amplitudes, retaining the
closed six-colour trace sum. -/
namespace AdS5CFT4.Perturbative.SO6R
set_option linter.unusedSimpArgs false
open Finset
open scoped BigOperators
variable {K : Type*} [CommRing K]
abbrev F:=Fin 6
abbrev Pair (K:Type*) := F→F→K
abbrev Triple (K:Type*) := F→F→F→K
def tr (f:Pair K):K:=∑j:F,f j j
def traceOp (f:Pair K):Pair K:=fun a b=>if a=b then tr f else 0
def permOp (f:Pair K):Pair K:=fun a b=>f b a
def R (u:K) (f:Pair K):Pair K:=fun a b=>u*(u+2)*f a b+(u+2)*f b a-u*traceOp f a b
def R12 (u:K) (f:Triple K):Triple K:=fun a b c=>R u (fun i j=>f i j c) a b
def R13 (u:K) (f:Triple K):Triple K:=fun a b c=>R u (fun i j=>f i b j) a c
def R23 (u:K) (f:Triple K):Triple K:=fun a b c=>R u (fun i j=>f a i j) b c
theorem traceOp_sq (f:Pair K):traceOp (traceOp f)=fun a b=>(6:K)*traceOp f a b:=by
  funext a b
  by_cases H:a=b
  · simp [traceOp,tr,H,Fintype.card_fin,nsmul_eq_mul]
  · simp [traceOp,H]
theorem trace_R (u:K) (f:Pair K):tr (R u f)=(u-1)*(u-2)*tr f:=by
  unfold tr R traceOp
  simp only [ite_true,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul]
  unfold tr
  ring
theorem regular (f:Pair K):R 0 f=fun a b=>(2:K)*f b a:=by funext a b;simp [R]
theorem inversion (u:K) (f:Pair K):R u (R (-u) f)=fun a b=>(1-u^2)*(4-u^2)*f a b:=by
  funext a b
  have E:tr (R (-u) f)=(-u-1)*(-u-2)*tr f:=trace_R _ _
  change u*(u+2)*R (-u) f a b+(u+2)*R (-u) f b a-u*traceOp (R (-u) f) a b=_
  unfold traceOp
  rw [E]
  by_cases H:a=b
  · subst b
    simp [R,traceOp];ring
  · simp [R,traceOp,H,Ne.symm H];ring
theorem symmetric_traceless (u:K) (f:Pair K) (S:∀a b,f b a=f a b) (T:tr f=0):
    R u f=fun a b=>(u+2)*(u+1)*f a b:=by
  funext a b;unfold R traceOp;rw [S,T];simp;ring
theorem antisymmetric (u:K) (f:Pair K) (A:∀a b,f b a= -f a b) (T:tr f=0):
    R u f=fun a b=>(u+2)*(u-1)*f a b:=by
  funext a b;unfold R traceOp;rw [A,T];simp;ring
def metric:Pair K:=fun a b=>if a=b then 1 else 0
theorem trace_metric:tr (metric:Pair K)=6:=by simp [tr,metric,Fintype.card_fin,nsmul_eq_mul]
theorem singlet (u:K):R u metric=fun a b=>(u-1)*(u-2)*metric a b:=by
  funext a b
  unfold R traceOp;rw [trace_metric]
  by_cases H:a=b
  · simp [metric,H];ring
  · simp [metric,H,Ne.symm H]
set_option maxHeartbeats 800000 in
theorem fundamental_Yang_Baxter (u v:K) (f:Triple K):
    R12 u (R13 (u+v) (R23 v f))=R23 v (R13 (u+v) (R12 u f)):=by
  funext a b c
  simp only [R12,R13,R23,R,traceOp,tr]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    ←Finset.sum_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_ite,ite_mul,
    mul_zero,ite_self]
  by_cases H:a=b
  · subst b
    by_cases E:a=c
    · subst c;simp [Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_const,Fintype.card_fin,nsmul_eq_mul];ring
    · simp [E,Ne.symm E,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_const,Fintype.card_fin,nsmul_eq_mul];ring
  · by_cases E:a=c
    · subst c;simp [H,Ne.symm H,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_const,Fintype.card_fin,nsmul_eq_mul];ring
    · by_cases J:b=c
      · subst c;simp [H,Ne.symm H,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_const,Fintype.card_fin,nsmul_eq_mul];ring
      · simp [H,Ne.symm H,E,Ne.symm E,J,Ne.symm J,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_const,Fintype.card_fin,nsmul_eq_mul];ring
end AdS5CFT4.Perturbative.SO6R
#print axioms AdS5CFT4.Perturbative.SO6R.fundamental_Yang_Baxter
#print axioms AdS5CFT4.Perturbative.SO6R.inversion
