import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
/-! Actual Poincaré-invariant Einstein-scalar domain wall in five
dimensions, mostly plus: du²+exp(2A(u))η_{ij}dx^idx^j. Coordinate
components and their first and second jets are kept separate. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall
open Real Filter
open scoped Topology BigOperators
inductive Ix | r | b (i:Fin 4) deriving DecidableEq
open Ix
def sum5(f:Ix→ℝ):ℝ:=f r+∑i:Fin 4,f (b i)
def eta(i:Fin 4):ℝ:=if i=0 then -1 else 1
theorem eta_sq(i:Fin 4):eta i*eta i=1:=by unfold eta;split_ifs <;>norm_num
def metric(A:ℝ):Ix→Ix→ℝ
  | r,r=>1
  | b i,b j=>if i=j then eta i*exp (2*A) else 0
  | _,_=>0
def inverse(A:ℝ):Ix→Ix→ℝ
  | r,r=>1
  | b i,b j=>if i=j then eta i*exp (-2*A) else 0
  | _,_=>0
def delta(a c:Ix):ℝ:=if a=c then 1 else 0
theorem genuine_inverse(A:ℝ)(a c:Ix):sum5 (fun k=>inverse A a k*metric A k c)=delta a c:=by
  cases a <;>cases c <;>simp [sum5,metric,inverse,delta,ite_mul,mul_ite]
  split_ifs with h
  · subst_vars
    rename_i i
    calc eta i*exp (-(2*A))*(eta i*exp (2*A))=(eta i*eta i)*(exp (-(2*A))*exp (2*A)):=by ring
      _=1:=by rw [eta_sq,←exp_add,neg_add_cancel,exp_zero];ring
  · simp [h]
def jet(A d:ℝ):Ix→Ix→ℝ
  | b i,b j=>if i=j then 2*d*eta i*exp (2*A) else 0
  | _,_=>0
def coordD(i:Ix)(f:ℝ→ℝ)(u:ℝ):ℝ:=if i=r then deriv f u else 0
theorem actual_metric_jet {A:ℝ→ℝ}{u d:ℝ}(h:HasDerivAt A d u)(a c:Ix):
    HasDerivAt (fun t=>metric (A t) a c) (jet (A u) d a c) u:=by
  cases a <;>cases c <;>simp only [metric,jet]
  all_goals try split_ifs
  all_goals try exact hasDerivAt_const _ _
  apply (((h.const_mul 2).exp).const_mul _).congr_deriv
  ring
def christoffel(A:ℝ→ℝ)(u:ℝ)(k a c:Ix):ℝ:=sum5 (fun p=>inverse (A u) k p/2*
    (coordD a (fun t=>metric (A t) p c) u+
     coordD c (fun t=>metric (A t) p a) u-
     coordD p (fun t=>metric (A t) a c) u))
def symbols(A d:ℝ):Ix→Ix→Ix→ℝ
  | r,b i,b j=>if i=j then -d*eta i*exp (2*A) else 0
  | b i,r,b j | b i,b j,r=>if i=j then d else 0
  | _,_,_=>0
theorem genuine_symbols {A:ℝ→ℝ}{u d:ℝ}(h:HasDerivAt A d u)(k a c:Ix):
  christoffel A u k a c=symbols (A u) d k a c:=by
  unfold christoffel coordD
  simp only [(actual_metric_jet h _ _).deriv]
  cases k <;>cases a <;>cases c <;>
    simp [sum5,inverse,jet,symbols,ite_mul,mul_ite,ite_div]
  all_goals repeat' split_ifs at *
  all_goals try subst_vars
  all_goals try simp_all [eta_sq]
  all_goals try rw [show exp (-2*A u)*exp (2*A u)=1 by rw [←exp_add];simp]
  all_goals try ring
  all_goals rename_i i
  all_goals rw [pow_two,eta_sq,one_mul]
  all_goals have e:exp (-(A u*2))*exp (A u*2)=1:=by rw [←exp_add,neg_add_cancel,exp_zero]
  all_goals linear_combination d*e
def symbolJet(A d dd:ℝ):Ix→Ix→Ix→ℝ
  | r,b i,b j=>if i=j then -(dd+2*d^2)*eta i*exp (2*A) else 0
  | b i,r,b j | b i,b j,r=>if i=j then dd else 0
  | _,_,_=>0
theorem actual_symbol_jet {A D:ℝ→ℝ}{u dd:ℝ}(h:HasDerivAt A (D u) u)(hD:HasDerivAt D dd u)
    (k a c:Ix):HasDerivAt (fun t=>symbols (A t) (D t) k a c) (symbolJet (A u) (D u) dd k a c) u:=by
  cases k <;>cases a <;>cases c <;>simp only [symbols,symbolJet]
  all_goals try split_ifs
  all_goals try exact hasDerivAt_const _ _
  all_goals try exact hD
  apply ((hD.neg.mul_const _).mul ((h.const_mul 2).exp)).congr_deriv
  simp only [Pi.neg_apply];ring
theorem connection_deriv {A D:ℝ→ℝ}{u dd:ℝ}(h:∀ᶠ t in 𝓝 u,HasDerivAt A (D t) t)(hu:HasDerivAt A (D u) u)(hD:HasDerivAt D dd u)
    (k a c:Ix):deriv (fun t=>christoffel A t k a c) u=symbolJet (A u) (D u) dd k a c:=by
  have eq:(fun t=>christoffel A t k a c)=ᶠ[𝓝 u](fun t=>symbols (A t) (D t) k a c):=h.mono (fun t ht=>genuine_symbols ht k a c)
  rw [eq.deriv_eq]
  exact (actual_symbol_jet hu hD k a c).deriv
def ricci(A:ℝ→ℝ)(u:ℝ)(a c:Ix):ℝ:=sum5 (fun k=>
    coordD k (fun t=>christoffel A t k a c) u-coordD c (fun t=>christoffel A t k a k) u+
    sum5 (fun l=>christoffel A u k k l*christoffel A u l a c-
      christoffel A u k c l*christoffel A u l a k))
def ricciComp(A d dd:ℝ):Ix→Ix→ℝ
  | r,r=> -4*(dd+d^2)
  | b i,b j=>if i=j then -(dd+4*d^2)*eta i*exp (2*A) else 0
  | _,_=>0
theorem sum_except(i:Fin 4)(X:ℝ):(∑j:Fin 4,if i=j then 0 else X)=3*X:=by
  have e(j:Fin 4):(if i=j then 0 else X)=X-(if j=i then X else 0):=by
    by_cases h:j=i
    · simp [h]
    · simp [h,Ne.symm h]
  simp_rw [e];rw [Finset.sum_sub_distrib];simp;ring
theorem actual_ricci {A D:ℝ→ℝ}{u dd:ℝ}(h:∀ᶠ t in 𝓝 u,HasDerivAt A (D t) t)(hu:HasDerivAt A (D u) u)(hD:HasDerivAt D dd u)(a c:Ix):
    ricci A u a c=ricciComp (A u) (D u) dd a c:=by
  unfold ricci coordD
  simp only [connection_deriv h hu hD,genuine_symbols hu]
  cases a <;>cases c <;>
    simp [sum5,ricciComp,symbols,symbolJet,ite_mul,mul_ite,ite_sub,sub_ite,Finset.sum_sub_distrib]
  all_goals repeat' split_ifs at *
  all_goals try subst_vars
  all_goals try simp_all
  all_goals try ring
  all_goals rw [sum_except] <;>ring
#print axioms genuine_inverse
#print axioms genuine_symbols
#print axioms actual_ricci
end AdS5CFT4.Moduli.RGWall
