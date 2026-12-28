import AdS5CFT4.Protected.RS5KernelAlgebra

/-! Algebraic numerator jets of the inversion-tensor kernel.
The real-coordinate derivative and radial scalar density are subsequently
checked separately; here the sums retain all five physical directions. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5
open AdS5CFT4.SUSY.SchurKK Matrix Finset
open scoped BigOperators
def dF(X:I→ℂ)(w:VS)(b a:I):V:=
   (-2/Q X) • (de b a • dotSource X w+X a • w b)+
   (4*X a*X b/Q X^2) • dotSource X w
lemma dF_div(X:I→ℂ)(w:VS)(hQ:Q X≠0):divergence (dF X w)=(-8/Q X) • dotSource X w:=by
  unfold divergence dF
  simp_rw [smul_add,smul_smul,sum_add_distrib,←sum_smul]
  have E:(∑b:I,(-2/Q X)*de b b)= -10/Q X:=by simp [de];ring
  have F:(∑b:I,4*X b*X b/Q X^2)=4/Q X:=by
    simp_rw [show ∀b:I,4*X b*X b/Q X^2=(4/Q X^2)*X b^2 from fun b=>by ring]
    rw [←mul_sum,show (∑b:I,X b^2)=Q X from rfl];field_simp [hQ]
  rw [show (∑b:I,(-2/Q X*X b) • w b)=(-2/Q X) • dotSource X w by
    rw [dotSource];simp_rw [←smul_smul,←smul_sum],E,F]
  module
lemma dF_homogeneous(X:I→ℂ)(w:VS)(hQ:Q X≠0)(a:I):
    (∑b:I,X b • dF X w b a)=0:=by
  unfold dF
  simp_rw [smul_add,smul_smul,sum_add_distrib]
  have E:(∑b:I,(X b*(-2/Q X*de b a)) • dotSource X w)=(X a*(-2/Q X)) • dotSource X w:=by
    rw [sum_eq_single a]
    · simp [de]
    · intro b hb h;simp [de,h]
    · simp
  have F:(∑b:I,(X b*(-2/Q X*X a)) • w b)=(-2*X a/Q X) • dotSource X w:=by
    simp_rw [show ∀b:I,X b*(-2/Q X*X a)=(-2*X a/Q X)*X b from fun b=>by ring,←smul_smul,←smul_sum]
    rfl
  have G:(∑b:I,(X b*(4*X a*X b/Q X^2)) • dotSource X w)=(4*X a/Q X) • dotSource X w:=by
    rw [←sum_smul]
    simp_rw [show ∀b:I,X b*(4*X a*X b/Q X^2)=(4*X a/Q X^2)*X b^2 from fun b=>by ring]
    rw [←mul_sum,show (∑b:I,X b^2)=Q X from rfl]
    congr 1;field_simp [hQ]
  rw [E,F,G];module
lemma dF_cliff(X:I→ℂ)(w:VS)(hT:traceSpin w=0)(a:I):
    diracVector (dF X w) a=(-2/Q X) • (Γ a *ᵥdotSource X w)+
      (4*X a/Q X^2) • (S X *ᵥ dotSource X w):=by
  unfold diracVector dF
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,smul_add,sum_add_distrib,smul_smul]
  have E:(∑b:I,(-2/Q X*de b a) • (Γ b *ᵥdotSource X w))=(-2/Q X) • (Γ a *ᵥdotSource X w):=by
    rw [sum_eq_single a]
    · simp [de]
    · intro b hb h;simp [de,h]
    · simp
  have F:(∑b:I,(-2/Q X*X a) • (Γ b *ᵥw b))=0:=by rw [←smul_sum,show (∑b:I,Γ b *ᵥw b)=traceSpin w from rfl,hT,smul_zero]
  have G:(∑b:I,(4*X a*X b/Q X^2) • (Γ b *ᵥdotSource X w))=
      (4*X a/Q X^2) • (S X *ᵥdotSource X w):=by
    rw [slash_apply];simp_rw [show ∀b:I,4*X a*X b/Q X^2=(4*X a/Q X^2)*X b from fun b=>by ring,←smul_smul,←smul_sum]
  rw [E,F,G,add_zero]
lemma full_slash_dF(X:I→ℂ)(w:VS)(hQ:Q X≠0)(hT:traceSpin w=0)(a:I):
    (∑b:I,Γ b *ᵥ(S X *ᵥdF X w b a))=(-2/Q X) • (Γ a *ᵥ(S X *ᵥdotSource X w)):=by
  simp_rw [slash_move,sum_sub_distrib,←Matrix.mulVec_sum,←smul_smul,←smul_sum]
  rw [dF_homogeneous X w hQ,smul_zero,zero_sub,show (∑b:I,Γ b *ᵥdF X w b a)=diracVector (dF X w) a from rfl,
    dF_cliff X w hT,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,slash_square_apply]
  have E:S X *ᵥ(Γ a *ᵥdotSource X w)=(2*X a) • dotSource X w-Γ a *ᵥ(S X *ᵥdotSource X w):=by
    rw [slash_move];module
  rw [E,smul_sub,smul_smul,smul_smul]
  have F:(4*X a/Q X^2)*Q X=4*X a/Q X:=by field_simp [hQ]
  rw [F];module
#print axioms dF_div
#print axioms dF_homogeneous
#print axioms full_slash_dF
end AdS5CFT4.Protected.RS5
