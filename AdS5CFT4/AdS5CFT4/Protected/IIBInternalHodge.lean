import AdS5CFT4.Protected.IIBInternalTwoFormAmbient
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
/-! The actual ambient Euclidean six-dimensional Hodge of the
holomorphic 3-form. Gaussian integers are used only to compute
the finite increasing wedge-basis signs exactly, and their
Mathlib ring homomorphism maps the result into the genuine complex
tensor. The orientation-reversing rank-one reflection identity
is also checked at the actual coefficient level. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTwo
open Finset Complex
open scoped BigOperators
abbrev Slot:=Finset Axis
abbrev GI:=GaussianInt
def gi:GI:=⟨0,1⟩
def grow(a:Fin 3)(i:Axis):GI:=if i.val=2*a.val then 1 else if i.val=2*a.val+1 then gi else 0
def gOmega(i j k:Axis):GI:=
 let a:=grow 0;let b:=grow 1;let c:=grow 2
 a i*(b j*c k-b k*c j)-a j*(b i*c k-b k*c i)+a k*(b i*c j-b j*c i)
def ix(I:Slot)(n:ℕ):Axis:=((List.finRange 6).filter (fun j=>j∈I)).getD n 0
def gAt(I:Slot):GI:=gOmega (ix I 0) (ix I 1) (ix I 2)
def swapSign(I J:Slot):ℤ:=(-1)^((I.product J).filter (fun p:Axis×Axis=>p.2<p.1)).card
def gint(a:ℤ):GI:=⟨a,0⟩
def gStar(I:Slot):GI:=gint (swapSign Iᶜ I)*gAt Iᶜ
lemma map_gint(a:ℤ):GaussianInt.toComplex (gint a)=a:=by simp [gint,GaussianInt.toComplex_def']
lemma map_gi:GaussianInt.toComplex gi=Complex.I:=by simp [gi,GaussianInt.toComplex_def']
lemma map_grow(a:Fin 3)(i:Axis):GaussianInt.toComplex (grow a i)=holRow a i:=by
 unfold grow holRow
 split_ifs <;>simp [map_gi]
lemma map_gOmega(i j k:Axis):GaussianInt.toComplex (gOmega i j k)=holOmega i j k:=by
 unfold gOmega holOmega omega
 simp only [map_add,map_sub,map_mul,map_grow]
def omegaAt(I:Slot):ℂ:=holOmega (ix I 0) (ix I 1) (ix I 2)
lemma map_gAt(I:Slot):GaussianInt.toComplex (gAt I)=omegaAt I:=map_gOmega _ _ _
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1300000 in
theorem star_gauss : ∀I:Slot,I.card=3→gStar I= -(gi*gAt I):=by decide +kernel
/-- Actual fixed Cartesian increasing component, *₆Ω=-iΩ. -/
theorem ambient_star(I:Slot)(h:I.card=3):
 (swapSign Iᶜ I:ℂ)*omegaAt Iᶜ= -(Complex.I*omegaAt I):=by
 have H:=congrArg GaussianInt.toComplex (star_gauss I h)
 simpa [gStar,map_gAt,map_gi,map_gint,map_mul,map_neg] using H
/-- The rank-one replacement coefficient in Ω on three columns,
when column b is modified in direction a. -/
def gReplace(I:Slot)(a b:Axis):GI:=
 (if b=ix I 0 then gOmega a (ix I 1) (ix I 2) else 0)+
 (if b=ix I 1 then gOmega (ix I 0) a (ix I 2) else 0)+
 (if b=ix I 2 then gOmega (ix I 0) (ix I 1) a else 0)
def replaceCoeff(I:Slot)(a b:Axis):ℂ:=GaussianInt.toComplex (gReplace I a b)
def gDualCorrection(I:Slot)(a b:Axis):GI:=
 gint (swapSign Iᶜ I)*gReplace Iᶜ a b-gi*gReplace I a b
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
theorem correction_diag : ∀I:Slot,∀a:Axis,I.card=3→gDualCorrection I a a= -(gi*gAt I):=by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem correction_off : ∀I:Slot,∀a b:Axis,I.card=3→a≠b→gDualCorrection I a b+gDualCorrection I b a=0:=by decide +kernel
def dualCorrection(I:Slot)(a b:Axis):ℂ:=
 (swapSign Iᶜ I:ℂ)*replaceCoeff Iᶜ a b-Complex.I*replaceCoeff I a b
lemma correction_symm(I:Slot)(a b:Axis)(h:I.card=3):
 dualCorrection I a b+dualCorrection I b a=if a=b then -(2*Complex.I*omegaAt I) else 0:=by
 by_cases E:a=b
 · subst b
   have H:=congrArg GaussianInt.toComplex (correction_diag I a h)
   have A:dualCorrection I a a= -(Complex.I*omegaAt I):=by
     simpa [dualCorrection,gDualCorrection,replaceCoeff,map_gAt,map_gi,map_gint,map_mul,map_sub,map_neg] using H
   rw [A];simp;ring
 · have H:=congrArg GaussianInt.toComplex (correction_off I a b h E)
   simpa [dualCorrection,gDualCorrection,replaceCoeff,map_gAt,map_gi,map_gint,map_mul,map_sub,map_add,E] using H
def correctionSum(I:Slot)(w:Chart6):ℂ:=∑a:Axis,∑b:Axis,(w a:ℂ)*(w b:ℂ)*replaceCoeff I a b
def q6(w:Chart6):ℝ:=∑i:Axis,w i^2
theorem weighted_correction(I:Slot)(h:I.card=3)(w:Chart6):
 (swapSign Iᶜ I:ℂ)*correctionSum Iᶜ w-Complex.I*correctionSum I w=
 -(Complex.I*omegaAt I)*(q6 w:ℂ):=by
 let F(a b:Axis):ℂ:=(w a:ℂ)*(w b:ℂ)*dualCorrection I a b
 have A:(∑a:Axis,∑b:Axis,F b a)=∑a:Axis,∑b:Axis,F a b:=sum_comm
 have B(a b:Axis):F a b+F b a=
   if a=b then -(2*Complex.I*omegaAt I)*(w a:ℂ)^2 else 0:=by
   unfold F
   rw [show (w b:ℂ)*(w a:ℂ)=(w a:ℂ)*(w b:ℂ) by ring,←mul_add,correction_symm I a b h]
   split_ifs with e
   · subst b;ring
   · ring
 have S:(∑a:Axis,∑b:Axis,(F a b+F b a))= -(2*Complex.I*omegaAt I)*(q6 w:ℂ):=by
   simp_rw [B]
   have E(a:Axis):(∑b:Axis,if a=b then -(2*Complex.I*omegaAt I)*(w a:ℂ)^2 else 0)=
     -(2*Complex.I*omegaAt I)*(w a:ℂ)^2:=by simp
   simp_rw [E,←mul_sum]
   unfold q6;push_cast;rfl
 simp_rw [Finset.sum_add_distrib] at S
 rw [A] at S
 have Z:(∑a:Axis,∑b:Axis,F a b)= -(Complex.I*omegaAt I)*(q6 w:ℂ):=by linear_combination S/2
 unfold correctionSum
 simp_rw [mul_sum,←Finset.sum_sub_distrib]
 convert Z using 1
 apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _
 unfold F dualCorrection;ring
def reflectionOmega(I:Slot)(w:Chart6):ℂ:=omegaAt I-(2/(q6 w:ℂ))*correctionSum I w
/-- Orientation reversal of the actual holomorphic 3-form reflected
components. In a stereographic normalized radial/tangent frame this
is the sign reversal of the ambient Euclidean Hodge condition. -/
theorem reflected_star(I:Slot)(h:I.card=3)(w:Chart6)(hn:q6 w≠0):
 (swapSign Iᶜ I:ℂ)*reflectionOmega Iᶜ w=Complex.I*reflectionOmega I w:=by
 unfold reflectionOmega
 have H:=ambient_star I h
 have Z:=weighted_correction I h w
 have C:(q6 w:ℂ)≠0:=by exact_mod_cast hn
 field_simp [C]
 linear_combination (q6 w:ℂ)*H-2*Z
end AdS5CFT4.Protected.KK.InternalTwo
#print axioms AdS5CFT4.Protected.KK.InternalTwo.ambient_star
#print axioms AdS5CFT4.Protected.KK.InternalTwo.reflected_star
