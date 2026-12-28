import AdS5CFT4.Protected.IIBThreeFormHodge
import Mathlib.Analysis.Calculus.FDeriv.Mul
/-! Actual coordinate exterior derivatives of separated bidegree
forms. All coefficients vary in the curved Poincare/stereographic
charts and the partDeriv derivatives are real Frechet derivatives.
The sign of a sphere-coordinate insertion counts all preceding AdS
coordinates, as in the ten-dimensional increasing wedge basis. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset
open scoped BigOperators
abbrev Chart:=Idx→ℝ
abbrev ProductChart:=Chart×Chart
abbrev Field:=Chart→Coeff
abbrev Field10:=ProductChart→Slot→Slot→ℂ
def basis(i:Idx):Chart:=fun j=>if j=i then 1 else 0
def before(I:Slot)(i:Idx):ℕ:=(I.filter (fun j => j < i)).card
def partDeriv(f:Chart→ℂ)(x:Chart)(i:Idx):ℂ:=fderiv ℝ f x (basis i)
def partialA(f:ProductChart→ℂ)(x:ProductChart)(i:Idx):ℂ:=fderiv ℝ f x (basis i,0)
def partialS(f:ProductChart→ℂ)(x:ProductChart)(i:Idx):ℂ:=fderiv ℝ f x (0,basis i)
def d5(A:Field)(x:Chart)(I:Slot):ℂ:=∑i∈I,(-1:ℂ)^(before I i)*partDeriv (fun y=>A y (I.erase i)) x i
def d10(W:Field10)(x:ProductChart)(I J:Slot):ℂ:=
 (∑i∈I,(-1:ℂ)^(before I i)*partialA (fun y=>W y (I.erase i) J) x i)+
 (∑j∈J,(-1:ℂ)^(I.card+before J j)*partialS (fun y=>W y I (J.erase j)) x j)
def productField(p q:ℕ)(A C:Field):Field10:=fun x I J=>
 if I.card=p ∧ J.card=q then A x.1 I*C x.2 J else 0
def smoothAt(A:Field)(x:Chart):Prop:=∀I:Slot,DifferentiableAt ℝ (fun y=>A y I) x
lemma diff_productA(f g:Chart→ℂ)(x:ProductChart)(i:Idx)(hf:DifferentiableAt ℝ f x.1)(hg:DifferentiableAt ℝ g x.2):
 partialA (fun y=>f y.1*g y.2) x i=partDeriv f x.1 i*g x.2:=by
 unfold partialA partDeriv
 let a:ProductChart→L[ℝ] Chart:=ContinuousLinearMap.fst ℝ Chart Chart
 let b:ProductChart→L[ℝ] Chart:=ContinuousLinearMap.snd ℝ Chart Chart
 have A:=hf.hasFDerivAt.comp x a.hasFDerivAt
 have B:=hg.hasFDerivAt.comp x b.hasFDerivAt
 have E:HasFDerivAt (fun y:ProductChart=>f y.1*g y.2)
  (f x.1 • ((fderiv ℝ g x.2).comp b)+g x.2 • ((fderiv ℝ f x.1).comp a)) x:=A.mul B
 rw [E.fderiv]
 simp [a,b];ring
lemma diff_productS(f g:Chart→ℂ)(x:ProductChart)(i:Idx)(hf:DifferentiableAt ℝ f x.1)(hg:DifferentiableAt ℝ g x.2):
 partialS (fun y=>f y.1*g y.2) x i=f x.1*partDeriv g x.2 i:=by
 unfold partialS partDeriv
 let a:ProductChart→L[ℝ] Chart:=ContinuousLinearMap.fst ℝ Chart Chart
 let b:ProductChart→L[ℝ] Chart:=ContinuousLinearMap.snd ℝ Chart Chart
 have A:=hf.hasFDerivAt.comp x a.hasFDerivAt
 have B:=hg.hasFDerivAt.comp x b.hasFDerivAt
 have E:HasFDerivAt (fun y:ProductChart=>f y.1*g y.2)
  (f x.1 • ((fderiv ℝ g x.2).comp b)+g x.2 • ((fderiv ℝ f x.1).comp a)) x:=A.mul B
 rw [E.fderiv]
 simp [a,b]
lemma partialA_zero(x:ProductChart)(i:Idx):partialA (fun _=>0) x i=0:=by simp [partialA]
lemma partialS_zero(x:ProductChart)(i:Idx):partialS (fun _=>0) x i=0:=by simp [partialS]
theorem derivative_A(p q:ℕ)(A C:Field)(x:ProductChart)(I J:Slot)(hi:I.card=p+1)(hj:J.card=q)
 (hA:smoothAt A x.1)(hC:smoothAt C x.2):
 d10 (productField p q A C) x I J=d5 A x.1 I*C x.2 J:=by
 unfold d10 d5
 have H(i:Idx)(h:i∈I):(I.erase i).card=p:=by rw [card_erase_of_mem h,hi];omega
 have E(i:Idx)(h:i∈I):
  partialA (fun y=>productField p q A C y (I.erase i) J) x i=
  partDeriv (fun y=>A y (I.erase i)) x.1 i*C x.2 J:=by
   simp only [productField,H i h,hj,and_self,if_true]
   exact diff_productA _ _ _ _ (hA _) (hC _)
 have D(j:Idx):partialS (fun y=>productField p q A C y I (J.erase j)) x j=0:=by
   have N:I.card≠p:=by omega
   simp [productField,N,partialS_zero]
 simp only [D,mul_zero,sum_const_zero,add_zero]
 rw [sum_mul];apply sum_congr rfl;intro i h;rw [E i h];ring
theorem derivative_S(p q:ℕ)(A C:Field)(x:ProductChart)(I J:Slot)(hi:I.card=p)(hj:J.card=q+1)
 (hA:smoothAt A x.1)(hC:smoothAt C x.2):
 d10 (productField p q A C) x I J=(-1:ℂ)^p*A x.1 I*d5 C x.2 J:=by
 unfold d10 d5
 have H(j:Idx)(h:j∈J):(J.erase j).card=q:=by rw [card_erase_of_mem h,hj];omega
 have E(j:Idx)(h:j∈J):
  partialS (fun y=>productField p q A C y I (J.erase j)) x j=
  A x.1 I*partDeriv (fun y=>C y (J.erase j)) x.2 j:=by
   simp only [productField,H j h,hi,and_self,if_true]
   exact diff_productS _ _ _ _ (hA _) (hC _)
 have D(i:Idx):partialA (fun y=>productField p q A C y (I.erase i) J) x i=0:=by
   have N:J.card≠q:=by omega
   simp [productField,N,partialA_zero]
 simp only [D,mul_zero,sum_const_zero,zero_add,hi,pow_add,mul_sum]
 apply sum_congr rfl;intro j h;rw [E j h];ring
/-- No additional bidegree appears from the actual first derivatives. -/
theorem derivative_other(p q:ℕ)(A C:Field)(x:ProductChart)(I J:Slot)
 (H:¬(I.card=p+1 ∧ J.card=q) ∧ ¬(I.card=p ∧ J.card=q+1)):
 d10 (productField p q A C) x I J=0:=by
 unfold d10
 have EA(i:Idx)(h:i∈I):¬((I.erase i).card=p ∧ J.card=q):=by
   rw [card_erase_of_mem h]
   rintro ⟨e,f⟩;apply H.1;exact ⟨by have P:I.card>0:=Finset.card_pos.mpr ⟨i,h⟩;omega,f⟩
 have ES(j:Idx)(h:j∈J):¬(I.card=p ∧ (J.erase j).card=q):=by
   rw [card_erase_of_mem h]
   rintro ⟨e,f⟩;apply H.2;exact ⟨e,by have P:J.card>0:=Finset.card_pos.mpr ⟨j,h⟩;omega⟩
 rw [show (∑i∈I,(-1:ℂ)^before I i*partialA (fun y=>productField p q A C y (I.erase i) J) x i)=0 by
   apply sum_eq_zero;intro i h;simp [productField,EA i h,partialA_zero]]
 rw [show (∑j∈J,(-1:ℂ)^(I.card+before J j)*partialS (fun y=>productField p q A C y I (J.erase j)) x j)=0 by
   apply sum_eq_zero;intro j h;simp [productField,ES j h,partialS_zero]]
 ring
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.derivative_A
#print axioms AdS5CFT4.Protected.KK.ThreeForm.derivative_S
#print axioms AdS5CFT4.Protected.KK.ThreeForm.derivative_other
