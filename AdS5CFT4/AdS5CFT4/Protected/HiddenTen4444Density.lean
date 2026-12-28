import AdS5CFT4.Protected.HiddenTen4444Charges
/-! The six literal charge-four Mellin terms in common
receiving variables. Each term has its own shift of the
original Mellin contour. The rational and Gamma-factor
identity is exact before that analytic contour issue. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open Complex MvPolynomial Finset

def gamma4444(t:Triple)(s z:ℂ):ℂ:=
 Gamma (2-s/2+t.1.val)^2*Gamma (2-z/2+t.2.1.val)^2*
 Gamma ((s+z)/2+t.2.2.val)^2
def coeff4444(t:Triple):ℂ:=1/((t.1.val.factorial:ℂ)^2*(t.2.1.val.factorial:ℂ)^2*(t.2.2.val.factorial:ℂ)^2)

theorem actual_charge_term4444(t:Triple)(s z U V S T:ℂ):
 (∏e:Edge,edgeCoeff (gl s z e) (cl U V S T e) (pairConfig t e).val)=
 coeff4444 t*gamma4444 t s z*(S/U)^t.1.val*(T/V)^t.2.1.val:=by
 simp [pairConfig,gl,cl,edgeCoeff,gamma4444,coeff4444,Fin.prod_univ_succ,div_eq_mul_inv]
 ring

def fromS(t:Triple)(s:ℂ):ℂ:=s-2*(2-(t.1.val:ℂ))
def fromT(t:Triple)(z:ℂ):ℂ:=z-2*(2-(t.2.1.val:ℂ))
def commonGamma44(s z:ℂ):ℂ:=Gamma (4-s/2)^2*Gamma (4-z/2)^2*Gamma ((s+z-4)/2)^2
def mon44(s z U V:ℂ):ℂ:=U^(s/2-2)*V^(z/2-4)
def rzU44(s z:ℂ):ℂ:=12-s-z

def rzTerm44(t:Triple)(s z σ τ:ℂ):ℂ:=
 coeff4444 t*τ^t.2.1.val*σ^t.2.2.val/
 ((s-6+2*t.1.val)*(z-6+2*t.2.1.val)*(rzU44 s z-6+2*t.2.2.val))

lemma gamma44_align(t:Triple)(h:t∈compositions)(s z:ℂ):
 gamma4444 t (fromS t s) (fromT t z)=commonGamma44 s z:=by
 have E:((t.1.val:ℂ)+(t.2.1.val:ℂ)+(t.2.2.val:ℂ))=2:=by exact_mod_cast (composition_degree t).mp h
 unfold gamma4444 fromS fromT commonGamma44
 rw [show 2-(s-2*(2-(t.1.val:ℂ)))/2+t.1.val=4-s/2 by ring,
   show 2-(z-2*(2-(t.2.1.val:ℂ)))/2+t.2.1.val=4-z/2 by ring,
   show (s-2*(2-(t.1.val:ℂ))+(z-2*(2-(t.2.1.val:ℂ))))/2+t.2.2.val=(s+z-4)/2 by linear_combination E]
lemma denominator44_align(t:Triple)(h:t∈compositions)(s z:ℂ):
 baseDen (fromS t s) (fromT t z)=
 -((s-6+2*t.1.val)*(z-6+2*t.2.1.val)*(rzU44 s z-6+2*t.2.2.val)):=by
 have E:((t.1.val:ℂ)+(t.2.1.val:ℂ)+(t.2.2.val:ℂ))=2:=by exact_mod_cast (composition_degree t).mp h
 unfold baseDen fromS fromT rzU44
 rw [show s-2*(2-(t.1.val:ℂ))-2=s-6+2*t.1.val by ring,
   show z-2*(2-(t.2.1.val:ℂ))-2=z-6+2*t.2.1.val by ring,
   show s-2*(2-(t.1.val:ℂ))+(z-2*(2-(t.2.1.val:ℂ)))-2=
    -(12-s-z-6+2*t.2.2.val) by linear_combination 2*E]
 ring

lemma mon44_align(t:Triple)(h:t∈compositions)(s z U V σ τ:ℂ)(Hu:U≠0)(Hv:V≠0)(Hs:σ≠0):
 baseMon (fromS t s) (fromT t z) U V*(U*σ)^2*(σ⁻¹/U)^t.1.val*(τ/σ/V)^t.2.1.val=
 mon44 s z U V*τ^t.2.1.val*σ^t.2.2.val:=by
 have N:t.1.val≤2:=by omega
 have H1:fromS t s/2-2=(s/2-2)-((2-t.1.val:ℕ):ℂ):=by
   unfold fromS
   push_cast [Nat.cast_sub N]
   ring
 have H2:fromT t z/2-2=(z/2-4)+(t.2.1.val:ℂ):=by unfold fromT;ring
 unfold baseMon mon44
 rw [H1,H2,Complex.cpow_sub _ _ Hu,Complex.cpow_natCast,Complex.cpow_add _ _ Hv,Complex.cpow_natCast]
 rcases t with ⟨i,j,k⟩
 fin_cases i <;>fin_cases j <;>fin_cases k <;>norm_num [compositions] at h
 all_goals
   norm_num
   try simp only [inv_pow]
   field_simp [Hu,Hv,Hs]
   <;>ring

def shiftedDensity44(t:Triple)(s z U V σ τ:ℂ):ℂ:=
 (-2:ℂ)*baseMon (fromS t s) (fromT t z) U V*(U*σ)^2*
 (∏e:Edge,edgeCoeff (gl (fromS t s) (fromT t z) e) (cl U V σ⁻¹ (τ/σ) e) (pairConfig t e).val)/
 baseDen (fromS t s) (fromT t z)

theorem actual_aligned_4444(t:Triple)(h:t∈compositions)(s z U V σ τ:ℂ)
 (Hu:U≠0)(Hv:V≠0)(Hs:σ≠0):
 shiftedDensity44 t s z U V σ τ=
 2*mon44 s z U V*commonGamma44 s z*rzTerm44 t s z σ τ:=by
 unfold shiftedDensity44
 rw [actual_charge_term4444,gamma44_align t h,denominator44_align t h]
 have A:
 (-2:ℂ)*baseMon (fromS t s) (fromT t z) U V*(U*σ)^2*
  (coeff4444 t*commonGamma44 s z*(σ⁻¹/U)^t.1.val*(τ/σ/V)^t.2.1.val)=
 (-2:ℂ)*coeff4444 t*commonGamma44 s z*
 (baseMon (fromS t s) (fromT t z) U V*(U*σ)^2*(σ⁻¹/U)^t.1.val*(τ/σ/V)^t.2.1.val):=by ring
 rw [A,mon44_align t h s z U V σ τ Hu Hv Hs]
 unfold rzTerm44
 rw [div_neg]
 ring

#print axioms actual_charge_term4444
#print axioms actual_aligned_4444
end AdS5CFT4.Protected.HiddenTen
