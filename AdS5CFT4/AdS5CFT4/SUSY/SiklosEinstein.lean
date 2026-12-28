import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! # Shock metric: the null Einstein equation, not an assumed scalar mass
Coordinates (u,v,x,y,z); g=z⁻²(−2du dv+dx²+dy²+dz²+F du²),
∂ᵥF=0. The exact inverse is *affine* in F. Direct Christoffel/Ricci
contractions give the Siklos profile equation, before linearization or
a δ(u) limit. Substituting F=z f yields the H³ massive scalar
(−Δ+3)f. We do not multiply distributions or assume an S-matrix. -/
open Finset Real
noncomputable section
namespace AdS5CFT4.SUSY.Siklos
abbrev I:=Fin 5
structure Jet where
  f:ℝ
  fu:ℝ
  fx:ℝ
  fy:ℝ
  fz:ℝ
  fxx:ℝ
  fyy:ℝ
  fzz:ℝ

def h (f:ℝ)(a b:I):ℝ:=if a=0 ∧ b=0 then f else if (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) then -1 else if a=b ∧ 2≤a.val then 1 else 0
def inv (f:ℝ)(a b:I):ℝ:=if a=1 ∧ b=1 then -f else if (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) then -1 else if a=b ∧ 2≤a.val then 1 else 0
def dF (P:Jet):I→ℝ:=![P.fu,0,P.fx,P.fy,P.fz]
def raiseF (P:Jet):I→ℝ:=![0,-P.fu,P.fx,P.fy,P.fz]
def delta (a b:I):ℝ:=if a=b then 1 else 0
def dh (P:Jet)(j b c:I):ℝ:=dF P j*delta b 0*delta c 0
def flat (P:Jet)(a b c:I):ℝ:=
  (-delta a 1*(dF P b*delta c 0+dF P c*delta b 0)-raiseF P a*delta b 0*delta c 0)/2

theorem inverse_exact (f:ℝ)(a b:I):(∑j:I,inv f a j*h f j b)=delta a b:=by
  fin_cases a <;>fin_cases b <;>norm_num [inv,h,delta,Fin.sum_univ_succ]

theorem flat_christoffel (P:Jet)(a b c:I):
    (∑j:I,inv P.f a j*(dh P b j c+dh P c j b-dh P j b c))/2=flat P a b c:=by
  have U (a:I):inv P.f a 0= -delta a 1:=by fin_cases a <;>norm_num [inv,delta]
  have R (a:I):(∑j:I,inv P.f a j*dF P j)=raiseF P a:=by
    fin_cases a <;>norm_num [inv,dF,raiseF,Fin.sum_univ_succ]
  have F (j:I):inv P.f a j*(dh P b j c+dh P c j b-dh P j b c)=
      (if j=0 then inv P.f a 0*(dF P b*delta c 0+dF P c*delta b 0) else 0)
      -inv P.f a j*dF P j*(delta b 0*delta c 0):=by
    unfold dh;by_cases k:j=0 <;>by_cases t:b=0 <;>by_cases u:c=0 <;>simp [k,t,u,delta] <;>ring
  simp_rw [F];rw [sum_sub_distrib,←sum_mul,R];simp [flat,U];ring

def G (P:Jet)(z:ℝ)(a b c:I):ℝ:=flat P a b c-
  (delta a b*delta c 4+delta a c*delta b 4-h P.f b c*delta a 4)/z

theorem conformal_christoffel (P:Jet){z:ℝ}(n:z≠0)(a b c:I):
    (∑j:I,(z^2*inv P.f a j)*
     ((dh P b j c/z^2-2*delta b 4*h P.f j c/z^3)+
      (dh P c j b/z^2-2*delta c 4*h P.f j b/z^3)-
      (dh P j b c/z^2-2*delta j 4*h P.f b c/z^3)))/2=G P z a b c:=by
  have F (j:I):(z^2*inv P.f a j)*
     ((dh P b j c/z^2-2*delta b 4*h P.f j c/z^3)+
      (dh P c j b/z^2-2*delta c 4*h P.f j b/z^3)-
      (dh P j b c/z^2-2*delta j 4*h P.f b c/z^3))=
     inv P.f a j*(dh P b j c+dh P c j b-dh P j b c)
     -inv P.f a j*h P.f j c*(2*delta b 4/z)
     -inv P.f a j*h P.f j b*(2*delta c 4/z)
     +(if j=4 then inv P.f a 4*(2*h P.f b c/z) else 0):=by
    by_cases a:j=4
    · subst j;rw [if_pos rfl,show delta 4 4=1 by rfl];field_simp [n] <;>ring
    · rw [if_neg a,show delta j 4=0 by simp [delta,a]];field_simp [n] <;>ring
  have X:inv P.f a 4=delta a 4:=by fin_cases a <;>norm_num [inv,delta]
  simp_rw [F];rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←sum_mul,←sum_mul,
    inverse_exact,inverse_exact];simp only [sum_ite_eq',mem_univ,if_true,X]
  unfold G;rw [←flat_christoffel];ring

def traceG (P:Jet)(z:ℝ)(a:I):=∑j:I,G P z j a j
theorem trace_exact (P:Jet)(z:ℝ)(a:I):traceG P z a= -5*delta a 4/z:=by
  fin_cases a <;>norm_num [traceG,G,h,delta,flat,dF,raiseF,Fin.sum_univ_succ] <;>ring

/-- The only diagonal-coordinate derivatives in ∂ₐΓᵃᵤᵤ. The second trace
∂ᵤΓᵃᵤₐ vanishes identically by trace_exact, since z is independent of u. -/
def dGamma (P:Jet)(z:ℝ):I→ℝ:=![0,0,-P.fxx/2,-P.fyy/2,-P.fzz/2+P.fz/z-P.f/z^2]
theorem z_source {z:ℝ}(n:z≠0)(F D:ℝ→ℝ)(a:ℝ)(u:HasDerivAt F (D z) z)(w:HasDerivAt D a z):
    HasDerivAt (fun s↦ -D s/2+F s/s) (-a/2+D z/z-F z/z^2) z:=by
  apply ((w.neg.div_const 2).add (u.fun_div (hasDerivAt_id z) n)).congr_deriv
  simp only [id_eq,one_mul,mul_one];field_simp [n] <;>ring

def ricUU (P:Jet)(z:ℝ):=∑a:I,(dGamma P z a+G P z a 0 0*traceG P z a-∑j:I,G P z a 0 j*G P z j 0 a)
def op (P:Jet)(z:ℝ):=P.fxx+P.fyy+P.fzz-3*P.fz/z

theorem null_einstein (P:Jet){z:ℝ}(n:z≠0):
    ricUU P z+4*(P.f/z^2)= -op P z/2:=by
  unfold ricUU; simp_rw [trace_exact]
  norm_num [op,dGamma,G,h,delta,flat,dF,raiseF,Fin.sum_univ_succ]
  field_simp [n] <;>ring

/-- f,fₓₓ,fᵧᵧ,f_z,f_zz are jets of the transverse field; each product
rule for F=z f is kept in the formula. The bracket is the actual
upper-half-space H³ Laplacian z²(∂ₓ²+∂ᵧ²+∂z²)−z∂z minus three. -/
theorem reduction {z:ℝ}(n:z≠0)(f fx fy fz fxx fyy fzz:ℝ):
    ricUU ⟨z*f,0,z*fx,z*fy,f+z*fz,z*fxx,z*fyy,2*fz+z*fzz⟩ z+4*(z*f/z^2)=
    -(z^2*(fxx+fyy+fzz)-z*fz-3*f)/(2*z):=by
  rw [null_einstein _ n];unfold op;simp;field_simp [n] <;>ring

#print axioms conformal_christoffel
#print axioms null_einstein
#print axioms reduction
end AdS5CFT4.SUSY.Siklos
