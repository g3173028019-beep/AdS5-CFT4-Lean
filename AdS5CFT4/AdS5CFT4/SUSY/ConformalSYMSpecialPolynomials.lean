import AdS5CFT4.SUSY.ConformalSYMSpecialCorrection
import AdS5CFT4.SUSY.ConformalSYMMixedFields
/-! Actual polynomial special conformal vector and its
independent measured derivative; the scalar Weyl factor is
not added heuristically. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin AdS5CFT4.Gauge

def polyLorSq:Poly4:=∑μ:Space,constantPoly (sig10 (extIndex μ))*MvPolynomial.X μ^2
def polySpecialDot(s η:V32):Poly4:=∑μ:Space,MvPolynomial.X μ*constantPoly (sig10 (extIndex μ)*velocity s η (extIndex μ))
def polySpecialV(s η:V32):Label→Poly4:=Sum.elim
 (fun μ=>polyLorSq*constantPoly (velocity s η (extIndex μ))-
    2*MvPolynomial.X μ*polySpecialDot s η)
 (fun a=>polyLorSq*constantPoly (velocity s η (intIndex a)))

def polyWeyl(s η:V32):Poly4:= -2*polySpecialDot s η
def polySpecialCorrection(s η:V32)(i:Label)(a:ScalarLabel):Poly4:=
 Sum.elim (fun μ=> -2*constantPoly (sig10 (extIndex μ))*MvPolynomial.X μ*
   constantPoly (velocity s η (intIndex a)))
 (fun b=>if b=a then polyWeyl s η else 0) i

lemma eval_poly_lorSq(x:Space→ℂ):MvPolynomial.eval x polyLorSq=lorSq x:=by
 rw [lorSq_read];simp [polyLorSq]
lemma eval_poly_specialDot(s η:V32)(x:Space→ℂ):
 MvPolynomial.eval x (polySpecialDot s η)=specialDot s η x:=by
 unfold polySpecialDot specialDot
 simp [mul_assoc]
theorem eval_poly_specialV(s η:V32)(x:Space→ℂ)(i:Label):
 MvPolynomial.eval x (polySpecialV s η i)=specialV s η x (labelEquiv.symm i):=by
 cases i with
 | inl μ => simp [polySpecialV,external_special,eval_poly_lorSq,eval_poly_specialDot,extIndex]
 | inr a => simp [polySpecialV,internal_special,eval_poly_lorSq,intIndex]
lemma eval_poly_correction(s η:V32)(x:Space→ℂ)(i:Label)(a:ScalarLabel):
 MvPolynomial.eval x (polySpecialCorrection s η i a)=specialCorrection s η x (labelEquiv.symm i) a:=by
 rw [actual_special_correction]
 cases i with
 | inl μ =>
    change MvPolynomial.eval x (polySpecialCorrection s η (.inl μ) a)= _
    rw [show labelEquiv.symm (Sum.inl μ)=extIndex μ from rfl,xCov_ext]
    have H:metric (extIndex μ) (intIndex a)=0:=by simp [metric]
    rw [H]
    simp [polySpecialCorrection] <;> ring <;> simp
 | inr b =>
    rw [show labelEquiv.symm (Sum.inr b)=intIndex b from rfl,xCov_int,int_metric]
    by_cases h:b=a <;> simp [polySpecialCorrection,h,polyWeyl,eval_poly_specialDot]

lemma d_poly_lorSq(ν:Space):polChart.partialD ν polyLorSq=
 2*constantPoly (sig10 (extIndex ν))*MvPolynomial.X ν:=by
 change MvPolynomial.pderiv ν polyLorSq=_
 unfold polyLorSq
 rw [map_sum]
 calc
  _=∑μ:Space,(if μ=ν then 2*constantPoly (sig10 (extIndex μ))*MvPolynomial.X μ else 0):=by
    apply Finset.sum_congr rfl;intro μ _
    rw [MvPolynomial.pderiv_C_mul,MvPolynomial.pderiv_pow]
    by_cases h:μ=ν
    · subst μ;rw [MvPolynomial.pderiv_X_self];simp [mul_assoc,mul_comm]
    · rw [MvPolynomial.pderiv_X_of_ne h];simp [h]
  _=_:=by simp [eq_comm]
lemma d_poly_specialDot(s η:V32)(ν:Space):polChart.partialD ν (polySpecialDot s η)=
 constantPoly (sig10 (extIndex ν)*velocity s η (extIndex ν)):=by
 change MvPolynomial.pderiv ν (polySpecialDot s η)=_
 unfold polySpecialDot
 simp [MvPolynomial.pderiv_mul,Pi.single_apply,eq_comm]

theorem d_poly_internal(s η:V32)(μ:Space)(a:ScalarLabel):
 polChart.partialD μ (polySpecialV s η (.inr a))=
 -(polySpecialCorrection s η (.inl μ) a):=by
 change MvPolynomial.pderiv μ (polyLorSq*constantPoly (velocity s η (intIndex a)))=_
 rw [MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,mul_zero,add_zero]
 change polChart.partialD μ polyLorSq*constantPoly (velocity s η (intIndex a))=_
 rw [d_poly_lorSq];simp [polySpecialCorrection]

lemma d_poly_external(s η:V32)(μ ν:Space):
 polChart.partialD ν (polySpecialV s η (.inl μ))=
 2*constantPoly (sig10 (extIndex ν))*MvPolynomial.X ν*constantPoly (velocity s η (extIndex μ))-
 (if μ=ν then 2*polySpecialDot s η else 0)-
 2*MvPolynomial.X μ*constantPoly (sig10 (extIndex ν)*velocity s η (extIndex ν)):=by
 have hC(z:ℂ):polChart.partialD ν (constantPoly z)=0:=MvPolynomial.pderiv_C
 have h2:polChart.partialD ν (2:Poly4)=0:=by
  change MvPolynomial.pderiv ν (2:Poly4)=0
  rw [show (2:Poly4)=MvPolynomial.C (2:ℂ) by exact (map_ofNat MvPolynomial.C 2).symm]
  exact MvPolynomial.pderiv_C
 have hX:polChart.partialD ν (MvPolynomial.X μ)= (if μ=ν then 1 else 0):=by
  change MvPolynomial.pderiv ν (MvPolynomial.X μ)=_
  by_cases h:μ=ν
  · subst μ;simp
  · rw [MvPolynomial.pderiv_X_of_ne h];simp [h]
 change polChart.partialD ν (polyLorSq*constantPoly (velocity s η (extIndex μ))-
       (2*MvPolynomial.X μ)*polySpecialDot s η)=_
 rw [map_sub,polChart.leibniz,polChart.leibniz,polChart.leibniz,hC,h2,hX,
   d_poly_lorSq,d_poly_specialDot]
 by_cases h:μ=ν <;> simp [h] <;> ring

theorem true_special_conformal_Killing(s η:V32)(μ ν:Space):
 constantPoly (sig10 (extIndex μ))*polChart.partialD ν (polySpecialV s η (.inl μ))+
 constantPoly (sig10 (extIndex ν))*polChart.partialD μ (polySpecialV s η (.inl ν))=
 2*constantPoly (metric (extIndex μ) (extIndex ν))*polyWeyl s η:=by
 rw [d_poly_external,d_poly_external,ext_metric]
 simp only [map_mul]
 by_cases h:μ=ν
 · subst ν;simp [polyWeyl];ring
 · simp [h,Ne.symm h];ring
#print axioms eval_poly_specialV
#print axioms eval_poly_correction
#print axioms d_poly_internal
#print axioms true_special_conformal_Killing
end AdS5CFT4.SUSY.ClassicalSYM
