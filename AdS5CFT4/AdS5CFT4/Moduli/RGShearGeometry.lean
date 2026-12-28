import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
/-! A genuine Lorentzian anisotropic wall with two base coordinates,
u,t, and three independent translation-invariant spacelike fibers.
This allows the tensor shear fluctuation to be derived from the
actual Einstein Ricci difference, not stipulated a test scalar. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Shear
open Real Filter
open scoped Topology BigOperators
inductive Ix | r | t | s (i:Fin 3) deriving DecidableEq
open Ix
abbrev BField:=Fin 3→ℝ→ℝ→ℝ
def sum5(f:Ix→ℝ):ℝ:=f r+f t+∑i:Fin 3,f (s i)
def metric(A:ℝ)(B:Fin 3→ℝ):Ix→Ix→ℝ
  | r,r=>1
  | t,t=> -exp (2*A)
  | s i,s j=>if i=j then exp (2*B i) else 0
  | _,_=>0
def invMetric(A:ℝ)(B:Fin 3→ℝ):Ix→Ix→ℝ
  | r,r=>1
  | t,t=> -exp (-2*A)
  | s i,s j=>if i=j then exp (-2*B i) else 0
  | _,_=>0
theorem exp_pair(x:ℝ):exp (-(2*x))*exp (2*x)=1:=by rw [←exp_add,neg_add_cancel,exp_zero]
theorem actual_inverse(A:ℝ)(B:Fin 3→ℝ)(a c:Ix):
    sum5 (fun k=>invMetric A B a k*metric A B k c)=(if a=c then 1 else 0):=by
  cases a <;>cases c <;>simp [sum5,invMetric,metric,ite_mul,mul_ite]
  all_goals try split_ifs
  all_goals try subst_vars
  all_goals try simp [show -2*A= -(2*A) by ring,exp_pair]
  all_goals try rw [show ∀x:ℝ,-2*x= -(2*x) from fun x=>by ring,exp_pair]
  all_goals try ring
def coordD(i:Ix)(F:ℝ→ℝ→ℝ)(u v:ℝ):ℝ:=
  match i with | r=>deriv (fun x=>F x v) u| t=>deriv (F u) v| s _=>0
structure FirstJets(A DA:ℝ→ℝ)(B BU BT:BField)(u v:ℝ):Prop where
  a:HasDerivAt A (DA u) u
  bu:∀i,HasDerivAt (fun x=>B i x v) (BU i u v) u
  bt:∀i,HasDerivAt (B i u) (BT i u v) v
def jet(A dA:ℝ)(B BU BT:Fin 3→ℝ)(i:Ix):Ix→Ix→ℝ
  | t,t=>if i=r then -2*dA*exp (2*A) else 0
  | s a,s c=>if a=c then
      (match i with | r=>2*BU a*exp (2*B a)| t=>2*BT a*exp (2*B a)| s _=>0) else 0
  | _,_=>0
theorem true_metric_jet {A DA:ℝ→ℝ}{B BU BT:BField}{u v:ℝ}
    (H:FirstJets A DA B BU BT u v)(i a c:Ix):
    coordD i (fun x y=>metric (A x) (fun j=>B j x y) a c) u v=
      jet (A u) (DA u) (fun j=>B j u v) (fun j=>BU j u v) (fun j=>BT j u v) i a c:=by
  cases i with
  | r =>
    cases a <;>cases c <;>simp only [coordD,metric,jet,if_pos rfl,deriv_const]
    · convert ((H.a.const_mul 2).exp.neg).deriv using 1 <;>simp <;>ring
    · split_ifs with he
      · exact (((H.bu _).const_mul 2).exp).deriv.trans (by ring)
      · simp
  | t =>
    cases a <;>cases c <;>simp only [coordD,metric,jet,Ix.noConfusion,if_false,deriv_const]
    · simp
    · split_ifs with he
      · exact (((H.bt _).const_mul 2).exp).deriv.trans (by ring)
      · simp
  | s i =>
    cases a <;>cases c <;>simp [coordD,jet]
def gamma(A:ℝ→ℝ)(B:BField)(u v:ℝ)(k a c:Ix):ℝ:=sum5 (fun j=>
  invMetric (A u) (fun i=>B i u v) k j/2*
  (coordD a (fun x y=>metric (A x) (fun i=>B i x y) j c) u v+
   coordD c (fun x y=>metric (A x) (fun i=>B i x y) j a) u v-
   coordD j (fun x y=>metric (A x) (fun i=>B i x y) a c) u v))
def gammaComp(A dA:ℝ)(B BU BT:Fin 3→ℝ):Ix→Ix→Ix→ℝ
  | r,t,t=>dA*exp (2*A)
  | t,r,t | t,t,r=>dA
  | r,s i,s j=>if i=j then -BU i*exp (2*B i) else 0
  | t,s i,s j=>if i=j then BT i*exp (2*B i-2*A) else 0
  | s i,r,s j | s i,s j,r=>if i=j then BU i else 0
  | s i,t,s j | s i,s j,t=>if i=j then BT i else 0
  | _,_,_=>0
theorem true_gamma {A DA:ℝ→ℝ}{B BU BT:BField}{u v:ℝ}
    (H:FirstJets A DA B BU BT u v)(k a c:Ix):
    gamma A B u v k a c=gammaComp (A u) (DA u) (fun i=>B i u v) (fun i=>BU i u v) (fun i=>BT i u v) k a c:=by
  unfold gamma;simp_rw [true_metric_jet H]
  cases k <;>cases a <;>cases c <;>
    simp [sum5,invMetric,jet,gammaComp,ite_mul,mul_ite,ite_div]
  all_goals try split_ifs at *
  all_goals try subst_vars
  all_goals try simp_all [show ∀x:ℝ,-2*x= -(2*x) from fun x=>by ring]
  all_goals try rw [exp_sub]
  all_goals try rw [show ∀x:ℝ,exp (-(2*x))*exp (2*x)=1 from exp_pair]
  all_goals try simp [exp_neg]
  all_goals try field_simp [exp_ne_zero]
  all_goals try ring
def curvatureFiber(A:ℝ→ℝ)(B:BField)(u v:ℝ)(i:Fin 3):ℝ:=
  sum5 (fun k=>coordD k (fun x y=>gamma A B x y k (s i) (s i)) u v-
    coordD (s i) (fun x y=>gamma A B x y k (s i) k) u v+
    sum5 (fun j=>gamma A B u v k k j*gamma A B u v j (s i) (s i)-
      gamma A B u v k (s i) j*gamma A B u v j (s i) k))
def fiberR(A dA:ℝ)(B BU BT BUU BTT:Fin 3→ℝ)(i:Fin 3):ℝ:=
  exp (2*B i)*(-(BUU i+(dA+∑j:Fin 3,BU j)*BU i)+
    exp (-2*A)*(BTT i+(∑j:Fin 3,BT j)*BT i))
theorem actual_ricci_fiber {A DA:ℝ→ℝ}{B BU BT:BField}{u v:ℝ}{BUU BTT:Fin 3→ℝ}
    (H:FirstJets A DA B BU BT u v)
    (nearU:∀ᶠ x in 𝓝 u,FirstJets A DA B BU BT x v)
    (nearT:∀ᶠ y in 𝓝 v,FirstJets A DA B BU BT u y)
    (hUU:∀i,HasDerivAt (fun x=>BU i x v) (BUU i) u)
    (hTT:∀i,HasDerivAt (BT i u) (BTT i) v)(i:Fin 3):
    curvatureFiber A B u v i=fiberR (A u) (DA u) (fun j=>B j u v) (fun j=>BU j u v)
      (fun j=>BT j u v) BUU BTT i:=by
  have eqR:(fun x=>gamma A B x v r (s i) (s i))=ᶠ[𝓝 u](fun x=> -BU i x v*exp (2*B i x v)):=by
    filter_upwards [nearU] with x hx;rw [true_gamma hx];simp [gammaComp]
  have eqT:(fun y=>gamma A B u y t (s i) (s i))=ᶠ[𝓝 v](fun y=> BT i u y*exp (2*B i u y-2*A u)):=by
    filter_upwards [nearT] with y hy;rw [true_gamma hy];simp [gammaComp]
  have dr:deriv (fun x=>gamma A B x v r (s i) (s i)) u=
      -(BUU i+2*BU i u v^2)*exp (2*B i u v):=by
    have d:HasDerivAt (fun x=>-BU i x v*exp (2*B i x v))
       (-BUU i*exp (2*B i u v)+(-BU i u v)*(exp (2*B i u v)*(2*BU i u v))) u:=by simpa only [Pi.neg_apply] using ((hUU i).neg.fun_mul (((H.bu i).const_mul 2).exp))
    rw [eqR.deriv_eq,d.deriv];ring
  have dt:deriv (fun y=>gamma A B u y t (s i) (s i)) v=
      (BTT i+2*BT i u v^2)*exp (2*B i u v-2*A u):=by
    have d:=((hTT i).fun_mul ((((H.bt i).const_mul 2).sub_const (2*A u)).exp))
    rw [eqT.deriv_eq,d.deriv]
    ring
  unfold curvatureFiber sum5
  simp only [coordD,dr,dt,true_gamma H]
  fin_cases i <;> simp [gammaComp,fiberR,Fin.sum_univ_three,exp_sub,exp_neg] <;>ring
#print axioms actual_inverse
#print axioms true_gamma
#print axioms actual_ricci_fiber
end AdS5CFT4.Moduli.RGWall.Shear
