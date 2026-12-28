import AdS5CFT4.Protected.HiddenTen3344Charges
/-! Genuine unequal-charge Gamma alignment for the 3344
off-diagonal first twist-eight long row. The additional
(34) Taylor factorial is explicit, and the receiving
Gamma arguments differ from the 4444 diagram until the
s=8 residue line is translated. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open Complex MvPolynomial Finset

def gamma34(t:Triple34)(s z:ℂ):ℂ:=
 Gamma (2-s/2+t.1.val)*Gamma (2-s/2+t.1.val+1)*
 Gamma (2-z/2+t.2.1.val)^2*Gamma ((s+z)/2+t.2.2.val)^2
def coeff34(t:Triple34):ℂ:=1/((t.1.val.factorial:ℂ)*((t.1.val+1).factorial:ℂ)*
 (t.2.1.val.factorial:ℂ)^2*(t.2.2.val.factorial:ℂ)^2)

theorem actual_charge_term34(t:Triple34)(s z U V S T:ℂ):
 (∏e:Edge,edgeCoeff (gl s z e) (cl U V S T e) (cfg34 t e).val)=
 coeff34 t*gamma34 t s z*(S/U)^t.1.val*(T/V)^t.2.1.val:=by
 simp [cfg34,gl,cl,edgeCoeff,gamma34,coeff34,Fin.prod_univ_succ,div_eq_mul_inv]
 rw [show 2-s*2⁻¹+((t.1.val:ℂ)+1)=2-s*2⁻¹+t.1.val+1 by ring]
 ring

def fromS34(t:Triple34)(s:ℂ):ℂ:=s-2*(1-(t.1.val:ℂ))
def fromT34(t:Triple34)(z:ℂ):ℂ:=z-(3-2*(t.2.1.val:ℂ))
def commonGamma34(s z:ℂ):ℂ:=Gamma (3-s/2)*Gamma (4-s/2)*Gamma ((7-z)/2)^2*Gamma ((s+z-3)/2)^2
def mon34(s z U V:ℂ):ℂ:=U^(s/2-2)*V^((z-7)/2)
def rzU34(s z:ℂ):ℂ:=10-s-z

def rzTerm34(t:Triple34)(s z σ τ:ℂ):ℂ:=
 coeff34 t*τ^t.2.1.val*σ^t.2.2.val/
 ((s-4+2*t.1.val)*(z-5+2*t.2.1.val)*(rzU34 s z-5+2*t.2.2.val))

lemma gamma34_align(t:Triple34)(h:t∈comp34)(s z:ℂ):
 gamma34 t (fromS34 t s) (fromT34 t z)=commonGamma34 s z:=by
 have E:((t.1.val:ℂ)+(t.2.1.val:ℂ)+(t.2.2.val:ℂ))=1:=by exact_mod_cast (degree34_eq t).mp h
 unfold gamma34 fromS34 fromT34 commonGamma34
 rw [show 2-(s-2*(1-(t.1.val:ℂ)))/2+t.1.val=3-s/2 by ring,
   show 3-s/2+1=4-s/2 by ring,
   show 2-(z-(3-2*(t.2.1.val:ℂ)))/2+t.2.1.val=(7-z)/2 by ring,
   show (s-2*(1-(t.1.val:ℂ))+(z-(3-2*(t.2.1.val:ℂ))))/2+t.2.2.val=(s+z-3)/2 by linear_combination E]
lemma denominator34_align(t:Triple34)(h:t∈comp34)(s z:ℂ):
 baseDen (fromS34 t s) (fromT34 t z)=
 -((s-4+2*t.1.val)*(z-5+2*t.2.1.val)*(rzU34 s z-5+2*t.2.2.val)):=by
 have E:((t.1.val:ℂ)+(t.2.1.val:ℂ)+(t.2.2.val:ℂ))=1:=by exact_mod_cast (degree34_eq t).mp h
 unfold baseDen fromS34 fromT34 rzU34
 rw [show s-2*(1-(t.1.val:ℂ))-2=s-4+2*t.1.val by ring,
   show z-(3-2*(t.2.1.val:ℂ))-2=z-5+2*t.2.1.val by ring,
   show s-2*(1-(t.1.val:ℂ))+(z-(3-2*(t.2.1.val:ℂ)))-2=
    -(10-s-z-5+2*t.2.2.val) by linear_combination 2*E]
 ring

lemma mon34_align(t:Triple34)(h:t∈comp34)(s z U V σ τ:ℂ)(Hu:U≠0)(Hv:V≠0)(Hs:σ≠0):
 baseMon (fromS34 t s) (fromT34 t z) U V*(U*σ)*(σ⁻¹/U)^t.1.val*(τ/σ/V)^t.2.1.val=
 mon34 s z U V*τ^t.2.1.val*σ^t.2.2.val:=by
 have N:t.1.val≤1:=by omega
 have H1:fromS34 t s/2-2=(s/2-2)-((1-t.1.val:ℕ):ℂ):=by
   unfold fromS34;push_cast [Nat.cast_sub N];ring
 have H2:fromT34 t z/2-2=((z-7)/2)+(t.2.1.val:ℂ):=by unfold fromT34;ring
 unfold baseMon mon34
 rw [H1,H2,Complex.cpow_sub _ _ Hu,Complex.cpow_natCast,Complex.cpow_add _ _ Hv,Complex.cpow_natCast]
 rcases t with ⟨i,j,k⟩
 fin_cases i <;>fin_cases j <;>fin_cases k <;>norm_num [comp34] at h
 all_goals norm_num;field_simp [Hu,Hv,Hs] <;>ring

def shiftedDensity34(t:Triple34)(s z U V σ τ:ℂ):ℂ:=
 (-2:ℂ)*baseMon (fromS34 t s) (fromT34 t z) U V*(U*σ)*
 (∏e:Edge,edgeCoeff (gl (fromS34 t s) (fromT34 t z) e) (cl U V σ⁻¹ (τ/σ) e) (cfg34 t e).val)/
 baseDen (fromS34 t s) (fromT34 t z)

theorem actual_aligned_3344(t:Triple34)(h:t∈comp34)(s z U V σ τ:ℂ)
 (Hu:U≠0)(Hv:V≠0)(Hs:σ≠0):
 shiftedDensity34 t s z U V σ τ=
 2*mon34 s z U V*commonGamma34 s z*rzTerm34 t s z σ τ:=by
 unfold shiftedDensity34
 rw [actual_charge_term34,gamma34_align t h,denominator34_align t h]
 have A:
 (-2:ℂ)*baseMon (fromS34 t s) (fromT34 t z) U V*(U*σ)*
  (coeff34 t*commonGamma34 s z*(σ⁻¹/U)^t.1.val*(τ/σ/V)^t.2.1.val)=
 (-2:ℂ)*coeff34 t*commonGamma34 s z*
 (baseMon (fromS34 t s) (fromT34 t z) U V*(U*σ)*(σ⁻¹/U)^t.1.val*(τ/σ/V)^t.2.1.val):=by ring
 rw [A,mon34_align t h s z U V σ τ Hu Hv Hs]
 unfold rzTerm34
 rw [div_neg]
 ring

#print axioms actual_charge_term34
#print axioms actual_aligned_3344
end AdS5CFT4.Protected.HiddenTen
