import AdS5CFT4.Perturbative.S4MirrorPoleSet
import AdS5CFT4.Perturbative.MirrorPolePartialReadout
/-! Actual monic denominator from physical roots and shifts, and true
proper numerator of the specified S=4 first wrapping mirror kernel.
No additional spectral factors guessed in the rational expansion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Finset Polynomial
open AdS5CFT4.Perturbative.MirrorPolePeriod
set_option backward.isDefEq.respectTransparency false

theorem shifted_root_product(Q:ℝ)(j:Fin 4)(z:ℂ):
    P ((z-I*(shiftLayer Q j:ℂ))/2)=(35/192)*∏i:Fin 4,(z-shiftedSite Q j i):=by
  rw [P_measured,Q4_factor]
  rw [Fin.prod_univ_four]
  change (35/12)*(((z-I*(shiftLayer Q j:ℂ))/2-aHi)*((z-I*(shiftLayer Q j:ℂ))/2+aHi)*
    ((z-I*(shiftLayer Q j:ℂ))/2-aLo)*((z-I*(shiftLayer Q j:ℂ))/2+aLo))=
    (35/192)*((z-(2*(aHi:ℂ)+I*(shiftLayer Q j:ℂ)))*(z-(2*(-(aHi:ℂ))+I*(shiftLayer Q j:ℂ)))*
      (z-(2*(aLo:ℂ)+I*(shiftLayer Q j:ℂ)))*(z-(2*(-(aLo:ℂ))+I*(shiftLayer Q j:ℂ))))
  ring
theorem actual_root_product {Q:ℝ}(H:1<Q)(z:ℂ):
    (poleDen (poleSites Q) (poleOrder Q)).eval z=
      D (Q:ℂ) z^4*R (Q:ℂ) z/(35/192)^4:=by
  rw [poleDen_eval,poleSites,prod_image (fun a _ b _ E=>poleSite_inj H E),
    Fintype.prod_sum_type]
  simp only [poleSite,Sum.elim_inl,Sum.elim_inr,site_order_center,site_order_shift H,pow_one]
  rw [Fin.prod_univ_two,Fintype.prod_prod_type]
  have C0:centerSite Q 0=I*(Q:ℂ):=by simp [centerSite]
  have C1:centerSite Q 1=(-I*(Q:ℂ)):=by simp [centerSite]
  rw [C0,C1]
  have C:(z-I*(Q:ℂ))^4*(z-(-I*(Q:ℂ)))^4=D (Q:ℂ) z^4:=by
    rw [←mul_pow]
    congr 1
    unfold D;ring_nf;rw [I_sq];ring
  rw [C]
  have E(j:Fin 4):(∏i:Fin 4,(z-shiftedSite Q j i))=P ((z-I*(shiftLayer Q j:ℂ))/2)/(35/192):=by
    rw [shifted_root_product];ring
  simp_rw [E]
  rw [Fin.prod_univ_four]
  have H0:shiftLayer Q 0=Q+1:=rfl
  have H1:shiftLayer Q 1= -(Q+1):=rfl
  have H2:shiftLayer Q 2=Q-1:=rfl
  have H3:shiftLayer Q 3= -(Q-1):=rfl
  rw [H0,H1,H2,H3]
  push_cast
  unfold R
  have E1:(z-I*(-((Q:ℂ)+1)))/2=(z+I*((Q:ℂ)+1))/2:=by ring
  have E2:(z-I*(-((Q:ℂ)-1)))/2=(z+I*((Q:ℂ)-1))/2:=by ring
  rw [E1,E2]
  ring

def dPoly(Q:ℂ):Polynomial ℂ:=X^2+C (Q^2)
def aPoly(Q:ℂ):Polynomial ℂ:=(C (460+35*Q^2)-C 105*X^2)*C (1/288)
def numPoly(Q:ℂ):Polynomial ℂ:=aPoly Q*dPoly Q-C 2
def physicalNumerator(Q:ℝ):Polynomial ℂ:=C (16*(Q:ℂ)^2/(35/192)^4)*(numPoly (Q:ℂ))^2
theorem physicalNumerator_eval(Q:ℝ)(z:ℂ):
    (physicalNumerator Q).eval z=16*(Q:ℂ)^2*numFactor (Q:ℂ) z^2/(35/192)^4:=by
  simp [physicalNumerator,numPoly,dPoly,aPoly,numFactor,A,D]
  ring
theorem dPolyDegree(Q:ℂ):(dPoly Q).natDegree≤2:=by
  unfold dPoly
  exact (natDegree_add_le _ _).trans (by simp)
theorem aPolyDegree(Q:ℂ):(aPoly Q).natDegree≤2:=by
  unfold aPoly
  apply natDegree_mul_le.trans
  rw [natDegree_C,add_zero]
  apply (natDegree_sub_le _ _).trans
  have E:(C (105:ℂ)*X^2).natDegree≤2:=natDegree_mul_le.trans (by simp)
  simp only [natDegree_C,max_le_iff];exact ⟨by norm_num,E⟩
theorem numPolyDegree(Q:ℂ):(numPoly Q).natDegree≤4:=by
  unfold numPoly
  apply (natDegree_sub_le _ _).trans
  simp only [natDegree_C,max_le_iff]
  exact ⟨natDegree_mul_le.trans (by linarith [aPolyDegree Q,dPolyDegree Q]),by norm_num⟩
theorem actual_proper_degree {Q:ℝ}(H:1<Q):
    (physicalNumerator Q).degree<(poleDen (poleSites Q) (poleOrder Q)).degree:=by
  have E:(physicalNumerator Q).natDegree≤8:=by
    unfold physicalNumerator
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    apply natDegree_pow_le.trans
    linarith [numPolyDegree (Q:ℂ)]
  rw [degree_eq_natDegree (poleDen_monic _ _).ne_zero,poleDen_physical_degree H]
  exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))
theorem literal_kernel_ratio {Q:ℝ}(H:1<Q)(z:ℂ):
    rationalKernel (Q:ℂ) z=(physicalNumerator Q).eval z/(poleDen (poleSites Q) (poleOrder Q)).eval z:=by
  rw [actual_root_product H,physicalNumerator_eval]
  unfold rationalKernel
  ring
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.actual_root_product
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.actual_proper_degree
