import AdS5CFT4.Localization.DefectIndexTheta
/-! The actual elliptic pair factor of the 4d N=4 topologically
twisted T²×S² index (Hong–Liu, arXiv:1804.04592, Eq.2.4,
normalized additive arguments u/(2π)). Use the true convergent
theta₀ products, with the theta₁ phase restored. For balanced
three chemical potentials Σδ=1 its product is doubly periodic.
The localization residue/choice of BA representation is physical input. -/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.TwistedBethe
open DefectIndexTheta
def theta1Hat(τ u:ℂ):ℂ:=exp2 (-u/2)*physical τ u
def pair(τ δ z:ℂ):ℂ:=exp2 (-z)*(physical τ (δ+z)/physical τ (δ-z))
def kernel(τ:ℂ)(δ:Fin 3→ℂ)(z:ℂ):ℂ:=∏a,pair τ (δ a) z
theorem source_pair(τ δ z:ℂ):
    pair τ δ z=theta1Hat τ (δ+z)/theta1Hat τ (δ-z):=by
  unfold pair theta1Hat
  rw [←div_mul_div_comm,←exp2_sub,show -(δ+z)/2-(-(δ-z)/2)=-z by ring]
theorem expOne:exp2 1=1:=by
  unfold exp2
  rw [mul_one]
  exact Complex.exp_two_pi_mul_I
theorem expZero:exp2 0=1:=by unfold exp2;rw [mul_zero,exp_zero]
theorem pMinusOne(τ u:ℂ):physical τ (u-1)=physical τ u:=by
  have E:=period_one τ (u-1)
  rw [sub_add_cancel] at E
  exact E.symm
theorem pPlusTau {τ:ℂ}(T:0<τ.im)(u:ℂ):
    physical τ (u+τ)=-(exp2 u)⁻¹*physical τ u:=by
  have H:=period_tau T u
  apply mul_left_cancel₀ (neg_ne_zero.mpr (exp2_ne u))
  field_simp [exp2_ne u]
  simpa [neg_mul] using H.symm
theorem pMinusTau {τ:ℂ}(T:0<τ.im)(u:ℂ):
    physical τ (u-τ)= -exp2 (u-τ)*physical τ u:=by
  have H:=period_tau T (u-τ)
  rwa [sub_add_cancel] at H
theorem pairOne (τ δ z:ℂ):pair τ δ (z+1)=pair τ δ z:=by
  unfold pair
  rw [show -(z+1)=(-z)+(-1) by ring,exp2_add,show exp2 (-1)=1 by rw [exp2_neg,expOne,inv_one],mul_one,
    show δ+(z+1)=(δ+z)+1 by ring,show δ-(z+1)=(δ-z)-1 by ring,period_one,pMinusOne]
theorem pairTau {τ:ℂ}(T:0<τ.im)(δ z:ℂ):
    pair τ δ (z+τ)=exp2 (-2*δ)*pair τ δ z:=by
  unfold pair
  rw [show -(z+τ)=(-z)+(-τ) by ring,exp2_add,
    show δ+(z+τ)=(δ+z)+τ by ring,show δ-(z+τ)=(δ-z)-τ by ring,
    pPlusTau T,pMinusTau T]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_neg,neg_mul,neg_neg,inv_inv]
  have E:exp2 (-τ)*(exp2 (δ+z))⁻¹*(exp2 (δ-z-τ))⁻¹=exp2 (-2*δ):=by
    rw [←exp2_neg,←exp2_neg,←exp2_add,←exp2_add]
    congr 1;ring
  calc
    _=exp2 (-τ)*(exp2 (δ+z))⁻¹*(exp2 (δ-z-τ))⁻¹*
      (exp2 (-z)*physical τ (δ+z)*(physical τ (δ-z))⁻¹):=by ring
    _=_:=by rw [E];ring
theorem expProd {ι:Type*}[Fintype ι](x:ι→ℂ):
    (∏i,exp2 (x i))=exp2 (∑i,x i):=by
  unfold exp2
  rw [Finset.mul_sum,Complex.exp_sum]
theorem kernelOne (τ:ℂ)(δ:Fin 3→ℂ)(z:ℂ):kernel τ δ (z+1)=kernel τ δ z:=by
  unfold kernel;simp_rw [pairOne]
theorem kernelTau {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)(z:ℂ):
    kernel τ δ (z+τ)=kernel τ δ z:=by
  unfold kernel
  simp_rw [pairTau T,prod_mul_distrib,expProd,←mul_sum,B]
  rw [show (-2:ℂ)*1=-(1+1) by ring,exp2_neg,exp2_add,expOne,mul_one,inv_one,one_mul]
theorem pairNeg (τ δ z:ℂ):pair τ δ (-z)=(pair τ δ z)⁻¹:=by
  unfold pair
  rw [neg_neg,←sub_eq_add_neg,sub_neg_eq_add,exp2_neg]
  simp [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_assoc,mul_comm,mul_left_comm]
#print axioms source_pair
#print axioms kernelTau
end AdS5CFT4.Localization.TwistedBethe
