import AdS5CFT4.Perturbative.StringTransportJet
import Mathlib.Analysis.Normed.Operator.Mul
noncomputable section
namespace AdS5CFT4.Perturbative.StringLax.Closed
open scoped Topology
open Ordered Set
set_option backward.isDefEq.respectTransparency false
variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
abbrev Field (A:Type*):=ℝ→ℝ→A
structure Pair (A:Type*) [NormedRing A] [NormedAlgebra ℝ A] where
  a:Field A
  b:Field A
  bt:Field A
  as':Field A
  cb:Continuous b.uncurry
  cbt:Continuous bt.uncurry
  dt:∀t s,HasDerivAt (fun t=>b t s) (bt t s) t
  ds:∀t s,HasDerivAt (a t) (as' t s) s
  flat:∀t s,bt t s-as' t s+(a t s*b t s-b t s*a t s)=0
def leftMinus:A→L[ℝ] A→L[ℝ]A:= -(ContinuousLinearMap.mul ℝ A)
def B (P:Pair A):ℝ→ℝ→Op A:=fun t s=>leftMinus (P.b t s)
def D (P:Pair A):ℝ→ℝ→Op A:=fun t s=>leftMinus (P.bt t s)
theorem data (P:Pair A):Continuous (B P).uncurry ∧ Continuous (D P).uncurry ∧
    ∀t s,HasDerivAt (fun t=>B P t s) (D P t s) t:=
  ⟨leftMinus.continuous.comp P.cb,leftMinus.continuous.comp P.cbt,fun t s=>(leftMinus (A:=A)).hasFDerivAt.comp_hasDerivAt t (P.dt t s)⟩
def travel (P:Pair A) (t x:ℝ):A:=T (B P t) 1 x
def responseT (P:Pair A) (t x:ℝ):A:=(liftT (B P) (D P) 1 t x).2
def residual (P:Pair A) (t x:ℝ):A:=responseT P t x+P.a t x*travel P t x-travel P t x*P.a t 0
theorem spatial (P:Pair A) (t:ℝ) {R:ℝ} (R0:0≤R) {x:ℝ} (X:x∈Icc 0 R):
    HasDerivWithinAt (travel P t) (-(P.b t x*travel P t x)) (Icc 0 R) x:=
  on_interval ((data P).1.comp (continuous_const.prodMk continuous_id)) R0 1 X
theorem evolving (P:Pair A) (t:ℝ) {x:ℝ} (X:0≤x):HasDerivAt (fun u=>travel P u x) (responseT P t x) t:=
  (both (data P).1 (data P).2.1 (data P).2.2 1 t X).2
theorem residual_eq (P:Pair A) (t:ℝ) {R:ℝ} (R0:0≤R) {x:ℝ} (X:x∈Icc 0 R):
    HasDerivWithinAt (residual P t) (B P t x (residual P t x)) (Icc 0 R) x:=by
  have U:=spatial P t R0 X
  have dR:=response (data P).1 (data P).2.1 (data P).2.2 1 t R0 X
  have H:=(((dR.add ((P.ds t x).hasDerivWithinAt.mul U)).sub (U.mul_const (P.a t 0))))
  apply H.congr_deriv
  change (-(P.bt t x*travel P t x) + -(P.b t x*responseT P t x))+
    (P.as' t x*travel P t x+P.a t x*(-(P.b t x*travel P t x)))-
    (-(P.b t x*travel P t x))*P.a t 0= -(P.b t x*residual P t x)
  have G:=congrArg (fun z:A=>z*travel P t x) (P.flat t x)
  simp only [add_mul,sub_mul,zero_mul] at G
  unfold residual;linear_combination (norm := noncomm_ring) -G
theorem transgression (P:Pair A) (t:ℝ) {x:ℝ} (X:0≤x):
    responseT P t x=travel P t x*P.a t 0-P.a t x*travel P t x:=by
  have C:Continuous (B P t):=(data P).1.comp (continuous_const.prodMk continuous_id)
  have Z:residual P t 0=0:=by simp [residual,travel,responseT,liftT,at_zero]
  have H:=unique C X (fun s h=>residual_eq P t X h) Z
  have Y:=unique C X (u:=fun _=>0) (v:=0) (fun s _=>by simpa using (hasDerivWithinAt_const s (Icc 0 x) (0:A))) rfl
  have K:(residual P t x)=0:=(H (show x∈Icc 0 x from ⟨X,le_rfl⟩)).trans (Y ⟨X,le_rfl⟩).symm
  unfold residual at K;exact eq_sub_of_add_eq (sub_eq_zero.mp K)
theorem class_derivative (P:Pair A) {R:ℝ} (R0:0≤R) (period:∀t,P.a t R=P.a t 0) (t:ℝ):
    HasDerivAt (fun u=>travel P u R) (travel P t R*P.a t 0-P.a t 0*travel P t R) t:=by
  simpa [transgression P t R0,period] using evolving P t R0
theorem power_derivative (P:Pair A) {R:ℝ} (R0:0≤R) (period:∀t,P.a t R=P.a t 0) (m:ℕ) (t:ℝ):
    HasDerivAt (fun u=>travel P u R^m) (travel P t R^m*P.a t 0-P.a t 0*travel P t R^m) t:=by
  induction m with
  | zero=>simpa using hasDerivAt_const t (1:A)
  | succ m I=>
    simp only [pow_succ];apply (I.mul (class_derivative P R0 period t)).congr_deriv;noncomm_ring
theorem traces {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (P:Pair A) {R:ℝ} (R0:0≤R) (period:∀t,P.a t R=P.a t 0)
    (tr:A→L[ℝ]F) (cycle:∀X Y,tr (X*Y)=tr (Y*X)) (m:ℕ) (t u:ℝ):
    tr (travel P t R^m)=tr (travel P u R^m):=by
  have H (s:ℝ):HasDerivAt (fun z=>tr (travel P z R^m)) 0 s:=by
    simpa only [Function.comp_def,map_sub,cycle (travel P s R^m),sub_self] using tr.hasFDerivAt.comp_hasDerivAt s (power_derivative P R0 period m s)
  exact is_const_of_deriv_eq_zero (fun s=>(H s).differentiableAt) (fun s=>(H s).deriv) t u
end AdS5CFT4.Perturbative.StringLax.Closed
#print axioms AdS5CFT4.Perturbative.StringLax.Closed.traces
