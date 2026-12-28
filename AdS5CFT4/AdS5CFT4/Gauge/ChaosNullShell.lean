import AdS5CFT4.Moduli.D3BlackConnection
/-! # Independent null junction on a three-dimensional D3 horizon
Compare the actual transverse null second fundamental forms of the two
embeddings (0,V,x) and (0,V+h(x),x). The cancellation of gradients and
the trace coefficient 3 come from three (not two) tangent directions. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Shell
open AdS5CFT4.Moduli.Black
open Ix
-- Reuse the five-coordinate enumeration, v and r here denote Kruskal U,V.
def cov (A B:ℝ):Ix→Ix→ℝ
 | v,r|r,v=>A | x i,x j=>if i=j then B else 0 | _,_=>0
theorem inverse {A B:ℝ} (a:A≠0) (b:B≠0) (i j:Ix):sum5 (fun k=>cov A⁻¹ B⁻¹ i k*cov A B k j)=if i=j then 1 else 0:=by
  cases i <;>cases j <;>simp [cov,sum5,ite_mul,a,b]
def dCov (Ap Bp V:ℝ) (i j k:Ix):=if i=v then V*cov Ap Bp j k else 0
theorem actual_dCov {A B:ℝ→ℝ} {Ap Bp:ℝ} (a:HasDerivAt A Ap 0) (b:HasDerivAt B Bp 0) (V:ℝ) (i j k:Ix):
    HasDerivAt (fun z:ℝ=>cov (A ((if i=v then z else 0)*(V+(if i=r then z else 0))))
      (B ((if i=v then z else 0)*(V+(if i=r then z else 0)))) j k) (dCov Ap Bp V i j k) 0:=by
  cases i with
  | v =>
    have p:HasDerivAt (fun z:ℝ=>z*V) V 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const V
    have as:HasDerivAt A Ap ((0:ℝ)*V):=by simpa using a
    have bs:HasDerivAt B Bp ((0:ℝ)*V):=by simpa using b
    have as':=as.comp (h:=fun z:ℝ=>z*V) 0 p;have bs':=bs.comp (h:=fun z:ℝ=>z*V) 0 p
    cases j <;>cases k <;>simp [dCov,cov,Function.comp_def,mul_comm V] at * <;>first | exact as' | exact bs' | exact hasDerivAt_const _ _ | split_ifs <;>first | exact bs' | exact hasDerivAt_const _ _
  | r=>simp [dCov];exact hasDerivAt_const _ _
  | x i=>simp [dCov];exact hasDerivAt_const _ _
def gamma (A B Ap Bp V:ℝ) (k i j:Ix):=sum5 (fun l=>cov A⁻¹ B⁻¹ k l/2*(dCov Ap Bp V i l j+dCov Ap Bp V j l i-dCov Ap Bp V l i j))
def tangent (g:Fin 3→ℝ) (i:Fin 3):Ix→ℝ | v=>0 | r=>g i | x j=>if i=j then 1 else 0
def normal (A B:ℝ) (g:Fin 3→ℝ):Ix→ℝ | v=>A*(∑i,g i^2)/(2*B) | r=> -1 | x i=>g i
theorem induced (A B:ℝ) (g:Fin 3→ℝ) (i j:Fin 3):sum5 (fun a=>sum5 (fun b=>cov A B a b*tangent g i a*tangent g j b))=if i=j then B else 0:=by
  simp [sum5,cov,tangent,mul_ite,ite_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]
theorem null_normal {A B:ℝ} (a:A≠0) (b:B≠0) (g:Fin 3→ℝ):normal A B g r= -1 ∧
    (∀i,sum5 (fun k=>normal A B g k*tangent g i k)=0) ∧
    sum5 (fun i=>sum5 (fun j=>cov A⁻¹ B⁻¹ i j*normal A B g i*normal A B g j))=0:=by
  refine ⟨rfl,?_,?_⟩
  · intro i;simp [sum5,normal,tangent,mul_ite]
  · norm_num [sum5,normal,cov,Fin.sum_univ_three];field_simp [a,b] <;>ring
def accel (A B Ap Bp V:ℝ) (g:Fin 3→ℝ) (D:Fin 3→Fin 3→ℝ) (i j:Fin 3) (k:Ix):=
  (if k=r then D i j else 0)+sum5 (fun a=>sum5 (fun b=>gamma A B Ap Bp V k a b*tangent g i a*tangent g j b))
theorem embedded (A B Ap Bp V:ℝ) (g:Fin 3→ℝ) (D:Fin 3→Fin 3→ℝ) (i j:Fin 3) (k:Ix):
    accel A B Ap Bp V g D i j k=if k=r then D i j-(if i=j then V*Bp/(2*A) else 0) else 0:=by
  cases k <;>simp [accel,sum5,gamma,dCov,cov,tangent,ite_mul,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm] <;>split_ifs <;>subst_vars <;>ring
def form (A B Ap Bp V:ℝ) (g:Fin 3→ℝ) (D:Fin 3→Fin 3→ℝ) (i j:Fin 3):= -sum5 (fun k=>normal A B g k*accel A B Ap Bp V g D i j k)
def expansion (A B Ap Bp V:ℝ) (g:Fin 3→ℝ) (D:Fin 3→Fin 3→ℝ):=(∑i,form A B Ap Bp V g D i i)/B
theorem shape (A B Ap Bp V:ℝ) (g:Fin 3→ℝ) (D:Fin 3→Fin 3→ℝ) (i j:Fin 3):form A B Ap Bp V g D i j=D i j-(if i=j then V*Bp/(2*A) else 0):=by simp [form,sum5,normal,embedded]
theorem jump (A B Ap Bp V h:ℝ) (g:Fin 3→ℝ) (D:Fin 3→Fin 3→ℝ):
    expansion A B Ap Bp (V+h) g D-expansion A B Ap Bp V 0 0=((∑i,D i i)-3*Bp/(2*A)*h)/B:=by
  simp [expansion,shape,Fin.sum_univ_three];ring
#print axioms jump
end AdS5CFT4.Gauge.Chaos.Shell
