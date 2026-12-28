import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic
/-! Genuine null shell in arbitrary diagonal transverse screen at a
normal point. Generalize the previously measured three-screen
Gauge.ChaosNullShell proof to arbitrary individual scale factors
w_i(UV). This is needed because only the three exterior directions
change with UV, whereas the five round internal directions do not.
The null embedding, null normal, connection and second forms are
computed from the original metric jets, not from a guessed Helmholtz
screening equation. -/
noncomputable section
namespace AdS5CFT4.Moduli.KKShock
open Finset
open scoped BigOperators
inductive Ix (J:Type) where
  | u
  | v
  | y (i:J)
deriving DecidableEq
open Ix
variable {J:Type} [Fintype J] [DecidableEq J]
def sumAll (F:Ix J→ℝ):ℝ:=F u+F v+∑i,F (y i)
def cov(A:ℝ)(w:J→ℝ):Ix J→Ix J→ℝ
  | u,v | v,u=>A
  | y i,y j=>if i=j then w i else 0
  | _,_=>0

theorem inverse{A:ℝ}{w:J→ℝ}(HA:A≠0)(HW:∀i,w i≠0)(i j:Ix J):
    sumAll (fun k=>cov A⁻¹ (fun a=>(w a)⁻¹) i k*cov A w k j)=if i=j then 1 else 0:=by
  cases i <;>cases j <;>simp [cov,sumAll,ite_mul,HA,HW]
  split_ifs with h
  · subst_vars; exact inv_mul_cancel₀ (HW _)
  · rfl

def dCov(Ap:ℝ)(wp:J→ℝ)(V:ℝ)(i j k:Ix J):ℝ:=
  if i=u then V*cov Ap wp j k else 0

theorem actual_cov_jet{A:ℝ→ℝ}{w:ℝ→J→ℝ}{Ap:ℝ}{wp:J→ℝ}
    (HA:HasDerivAt A Ap 0)(HW:∀j,HasDerivAt (fun r=>w r j) (wp j) 0)
    (V:ℝ)(i j k:Ix J):
    HasDerivAt (fun t:ℝ=>cov (A ((if i=u then t else 0)*(V+(if i=v then t else 0))))
      (w ((if i=u then t else 0)*(V+(if i=v then t else 0)))) j k) (dCov Ap wp V i j k) 0:=by
  cases i with
  | u=>
    have x:HasDerivAt (fun t:ℝ=>t*V) V 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const V
    have a:HasDerivAt A Ap ((0:ℝ)*V):=by simpa using HA
    have c:=a.comp (h:=fun t:ℝ=>t*V) 0 x
    have d(i:J):HasDerivAt (fun t:ℝ=>w (t*V) i) (wp i*V) 0:=by
      have h:HasDerivAt (fun r=>w r i) (wp i) ((0:ℝ)*V):=by simpa using HW i
      exact h.comp (h:=fun t:ℝ=>t*V) 0 x
    cases j <;> cases k <;> simp [dCov,cov,Function.comp_def,mul_comm V] at * <;>
      first | exact c | exact d _ | exact hasDerivAt_const _ _ | split_ifs <;> first | exact d _ | exact hasDerivAt_const _ _
  | v=>simp [dCov];exact hasDerivAt_const _ _
  | y i=>simp [dCov];exact hasDerivAt_const _ _

def gamma(A:ℝ)(w:J→ℝ)(Ap:ℝ)(wp:J→ℝ)(V:ℝ)(k i j:Ix J):ℝ:=
  sumAll (fun l=>cov A⁻¹ (fun a=>(w a)⁻¹) k l/2*
    (dCov Ap wp V i l j+dCov Ap wp V j l i-dCov Ap wp V l i j))

def tangent(g:J→ℝ)(i:J):Ix J→ℝ
  | u=>0
  | v=>g i
  | y j=>if i=j then 1 else 0
def normal(A:ℝ)(w g:J→ℝ):Ix J→ℝ
  | u=>A*(∑i,g i^2/w i)/2
  | v=> -1
  | y i=>g i

theorem measured_induced(A:ℝ)(w g:J→ℝ)(i j:J):
    sumAll (fun a=>sumAll (fun b=>cov A w a b*tangent g i a*tangent g j b))=
      if i=j then w i else 0:=by
  simp [sumAll,cov,tangent,mul_ite,ite_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]

theorem measured_normal{A:ℝ}{w:J→ℝ}(HA:A≠0)(HW:∀i,w i≠0)(g:J→ℝ):
    normal A w g v= -1 ∧
    (∀i,sumAll (fun k=>normal A w g k*tangent g i k)=0) ∧
    sumAll (fun i=>sumAll (fun j=>cov A⁻¹ (fun a=>(w a)⁻¹) i j*normal A w g i*normal A w g j))=0:=by
  refine ⟨rfl,?_,?_⟩
  · intro i
    simp [sumAll,normal,tangent,mul_ite]
  · simp [sumAll,normal,cov,ite_mul,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq]
    have E:(∑i,(w i)⁻¹*g i*g i)=∑i,g i^2/w i:=by apply Finset.sum_congr rfl;intro i _;ring
    rw [E]
    field_simp [HA]
    <;>ring

def acceleration(A:ℝ)(w:J→ℝ)(Ap:ℝ)(wp:J→ℝ)(V:ℝ)(g:J→ℝ)(D:J→J→ℝ)
    (i j:J)(k:Ix J):ℝ:=
  (if k=v then D i j else 0)+sumAll (fun a=>sumAll (fun b=>
    gamma A w Ap wp V k a b*tangent g i a*tangent g j b))

theorem actual_acceleration(A:ℝ)(w:J→ℝ)(Ap:ℝ)(wp:J→ℝ)(V:ℝ)(g:J→ℝ)(D:J→J→ℝ)
    (i j:J)(k:Ix J):
    acceleration A w Ap wp V g D i j k=
      if k=v then D i j-(if i=j then V*wp i/(2*A) else 0) else 0:=by
  cases k <;>simp [acceleration,sumAll,gamma,dCov,cov,tangent,ite_mul,mul_ite,
    Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm] <;>split_ifs <;>subst_vars <;>ring

def form(A:ℝ)(w:J→ℝ)(Ap:ℝ)(wp:J→ℝ)(V:ℝ)(g:J→ℝ)(D:J→J→ℝ)(i j:J):ℝ:=
  -sumAll (fun k=>normal A w g k*acceleration A w Ap wp V g D i j k)
def expansion(A:ℝ)(w:J→ℝ)(Ap:ℝ)(wp:J→ℝ)(V:ℝ)(g:J→ℝ)(D:J→J→ℝ):ℝ:=
  ∑i,form A w Ap wp V g D i i/w i

theorem actual_shape(A:ℝ)(w:J→ℝ)(Ap:ℝ)(wp:J→ℝ)(V:ℝ)(g:J→ℝ)(D:J→J→ℝ)(i j:J):
    form A w Ap wp V g D i j=D i j-(if i=j then V*wp i/(2*A) else 0):=by
  simp [form,sumAll,normal,actual_acceleration]

theorem actual_jump(A:ℝ)(w:J→ℝ)(Ap:ℝ)(wp:J→ℝ)(V h:ℝ)(g:J→ℝ)(D:J→J→ℝ):
    expansion A w Ap wp (V+h) g D-expansion A w Ap wp V 0 0=
      (∑i,D i i/w i)-h/(2*A)*(∑i,wp i/w i):=by
  unfold expansion
  simp only [actual_shape,ite_true,Pi.zero_apply,zero_sub,←sum_sub_distrib]
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

#print axioms actual_cov_jet
#print axioms measured_normal
#print axioms actual_jump
end AdS5CFT4.Moduli.KKShock
