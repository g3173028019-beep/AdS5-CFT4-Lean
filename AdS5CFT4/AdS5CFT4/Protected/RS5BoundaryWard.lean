import AdS5CFT4.Protected.RS5ActualKernelJets

/-! True separated four-dimensional tensor-spinor Ward rows for the
massless gravitino boundary response. At X₀=0 the response radial
component vanishes, but the radial derivative of that component
on the 5d extension does not. Subtracting this derivative is
essential to the actual tangential conservation equation. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5
open AdS5CFT4.SUSY.SchurKK Matrix Finset
open scoped BigOperators
def rawResponse(X:I→ℂ)(w:VS):VS:=fun a=>(1/Q X^4) • (S X *ᵥinvVector X w a)
def responseJet(X:I→ℂ)(w:VS):Jet:=fun b a=>
    (-8*X b/Q X^5) • (S X *ᵥinvVector X w a)+(1/Q X^4) • (Γ b *ᵥinvVector X w a)+(1/Q X^4) • (S X *ᵥdF X w b a)
lemma response_trace(X:I→ℂ)(w:VS)(hT:traceSpin w=0)(hQ:Q X≠0):traceSpin (rawResponse X w)=0:=by
  unfold traceSpin rawResponse
  simp_rw [Matrix.mulVec_smul,←smul_sum]
  rw [show (∑a:I,Γ a *ᵥ(S X *ᵥinvVector X w a))=traceSpin (fun a=>S X *ᵥinvVector X w a) from rfl,inversion_trace_zero X w hQ hT,smul_zero]
lemma extension_div(X:I→ℂ)(w:VS)(hT:traceSpin w=0)(hQ:Q X≠0):
    divergence (responseJet X w)=(-2/Q X^5) • (S X *ᵥdotSource X w):=by
  unfold divergence responseJet
  simp_rw [sum_add_distrib,←smul_sum,←Matrix.mulVec_smul,←Matrix.mulVec_sum]
  have E:(∑b:I,(-8*X b/Q X^5) • invVector X w b)= (8/Q X^5) • dotSource X w:=by
    simp_rw [show ∀b:I,-8*X b/Q X^5=(-8/Q X^5)*X b from fun b=>by ring,←smul_smul,←smul_sum]
    rw [show (∑b:I,X b • invVector X w b)=dotSource X (invVector X w) from rfl,dot_inv X w hQ,smul_neg,←neg_smul]
    rw [show -(-8/Q X^5)=8/Q X^5 by ring]
  rw [E,Matrix.mulVec_smul,show (∑b:I,Γ b *ᵥinvVector X w b)=traceSpin (invVector X w) from rfl,
    gamma_dot_inv X w hT,show (∑b:I,dF X w b b)=divergence (dF X w) from rfl,dF_div X w hQ,Matrix.mulVec_smul]
  simp only [smul_smul]
  have A:(1/Q X^4)*(-2/Q X)=-2/Q X^5:=by field_simp [hQ] <;>ring
  have B:(1/Q X^4)*(-8/Q X)=-8/Q X^5:=by field_simp [hQ] <;>ring
  rw [A,B]
  change (8/Q X^5) • (S X *ᵥdotSource X w)+(-2/Q X^5) • (S X *ᵥdotSource X w)+(-8/Q X^5) • (S X *ᵥdotSource X w)=_
  rw [←add_smul,←add_smul]
  rw [show (8/Q X^5+(-2/Q X^5)+(-8/Q X^5))=(-2/Q X^5) by ring,Matrix.mulVec_smul]
lemma response_radial_zero(X:I→ℂ)(w:VS)(h0:w 0=0)(hX:X 0=0):rawResponse X w 0=0:=by
  unfold rawResponse;rw [radial_inv X w h0,hX,mul_zero,zero_div,zero_smul,Matrix.mulVec_zero,smul_zero]
lemma extension_radial_derivative(X:I→ℂ)(w:VS)(h0:w 0=0)(hX:X 0=0):
    responseJet X w 0 0=(-2/Q X^5) • (S X *ᵥdotSource X w):=by
  have F:invVector X w 0=0:=by rw [radial_inv X w h0,hX,mul_zero,zero_div,zero_smul]
  have E:dF X w 0 0=(-2/Q X) • dotSource X w:=by unfold dF;rw [hX];simp [de]
  unfold responseJet
  rw [hX,F,E,Matrix.mulVec_zero,Matrix.mulVec_zero,smul_zero,smul_zero,zero_add,zero_add,Matrix.mulVec_smul,smul_smul]
  rw [show (1/Q X^4)*(-2/Q X)=-2/Q X^5 by by_cases H:Q X=0 <;>simp [H] <;>field_simp [H] <;>ring]
theorem tangential_Ward(X:I→ℂ)(w:VS)(hT:traceSpin w=0)(h0:w 0=0)(hX:X 0=0)(hQ:Q X≠0):
   (∑a:Fin 4,Γ a.succ *ᵥ rawResponse X w a.succ)=0∧
   (∑a:Fin 4,responseJet X w a.succ a.succ)=0:=by
  have T:=response_trace X w hT hQ
  have D:=extension_div X w hT hQ
  unfold traceSpin at T
  rw [Fin.sum_univ_succ,response_radial_zero X w h0 hX,Matrix.mulVec_zero,zero_add] at T
  unfold divergence at D
  rw [Fin.sum_univ_succ,extension_radial_derivative X w h0 hX] at D
  exact ⟨T,add_left_cancel (D.trans (add_zero _).symm)⟩
lemma inverse_entry_jet_nonzero(Y:R5)(hQ0:Q (CX Y)≠0)(w:VS)(b a:I)(j:Spin):
    HasDerivAt (fun t=>invVector (CX (shift Y b t)) w a j) (dF (CX Y) w b a j) 0:=by
  have hQ:Q (CX (shift Y b 0))≠0:=by rw [shift_zero];exact hQ0
  have H:=(((coord_C_deriv Y b a).const_mul 2).div (Q_jet Y b) hQ).mul (dot_jet Y b w j)
  have J:HasDerivAt (fun t=>w a j-(2*CX (shift Y b t) a/Q (CX (shift Y b t)))*dotSource (CX (shift Y b t)) w j) _ 0:=
    (hasDerivAt_const 0 (w a j)).sub H
  convert J using 1
  · funext t;rfl
  · simp only [dF,Pi.div_apply,Pi.mul_apply,shift_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,CX,zero_sub]
    have E:=hQ0
    change (-2/Q (CX Y))*(de b a*dotSource (CX Y) w j+(Y a:ℂ)*w b j)+
       (4*(Y a:ℂ)*(Y b:ℂ)/Q (CX Y)^2)*dotSource (CX Y) w j = _
    field_simp [E];ring
lemma numerator_entry_jet_nonzero(Y:R5)(hQ0:Q (CX Y)≠0)(w:VS)(b a:I)(j:Spin):
    HasDerivAt (fun t=>(S (CX (shift Y b t))*ᵥinvVector (CX (shift Y b t)) w a) j)
      ((Γ b *ᵥinvVector (CX Y) w a+S (CX Y)*ᵥdF (CX Y) w b a) j) 0:=by
  have H:HasDerivAt (fun t=>∑k:Spin,S (CX (shift Y b t)) j k*invVector (CX (shift Y b t)) w a k)
      (∑k:Spin,(Γ b j k*invVector (CX Y) w a k+S (CX Y) j k*dF (CX Y) w b a k)) 0:=by
    apply HasDerivAt.fun_sum;intro k hk
    simpa only [shift_zero,Pi.mul_apply] using ((slash_entry_jet Y b j k).fun_mul (inverse_entry_jet_nonzero Y hQ0 w b a k))
  simpa only [Matrix.mulVec, dotProduct,Pi.add_apply,sum_add_distrib] using H
lemma resp_entry_actual(Y:R5)(hQ:Q (CX Y)≠0)(w:VS)(b a:I)(j:Spin):
    HasDerivAt (fun t=>rawResponse (CX (shift Y b t)) w a j) (responseJet (CX Y) w b a j) 0:=by
  have H:Q (CX (shift Y b 0))^4≠0:=by rw [shift_zero];exact pow_ne_zero _ hQ
  have R:HasDerivAt (fun t=>1/Q (CX (shift Y b t))^4) (-8*(Y b:ℂ)/Q (CX Y)^5) 0:=by
    have E:=(hasDerivAt_const (0:ℝ) (1:ℂ)).fun_div ((Q_jet Y b).pow 4) (by simpa only [Pi.pow_apply] using H)
    convert E using 1
    simp only [Pi.pow_apply,shift_zero]
    field_simp [hQ];ring
  have E:=R.fun_mul (numerator_entry_jet_nonzero Y hQ w b a j)
  convert E using 1
  · funext t;rfl
  · simp only [responseJet,Pi.add_apply,Pi.smul_apply,smul_eq_mul,shift_zero,CX];ring
/-- Actual separated response is tangent gamma-traceless and conserved;
all original derivatives are taken at X0=0, not a formal z-limit of
an unverified differentiated infinite series. -/
theorem physical_boundary_Ward(Y:R5)(hY:Y 0=0)(hQ:Q (CX Y)≠0)(w:VS)(h0:w 0=0)(hT:traceSpin w=0):
    (∑a:Fin 4,Γ a.succ *ᵥrawResponse (CX Y) w a.succ)=0∧
    (∑a:Fin 4,fun j:Spin=>deriv (fun t=>rawResponse (CX (shift Y a.succ t)) w a.succ j) 0)=0:=by
  have H:(CX Y) 0=0:=by simp [CX,hY]
  obtain ⟨T,D⟩:=tangential_Ward (CX Y) w hT h0 H hQ
  refine ⟨T,?_⟩
  have E(a:Fin 4):(fun j:Spin=>deriv (fun t=>rawResponse (CX (shift Y a.succ t)) w a.succ j) 0)=responseJet (CX Y) w a.succ a.succ:=by
    funext j;exact (resp_entry_actual Y hQ w a.succ a.succ j).deriv
  simp_rw [E];exact D
#print axioms tangential_Ward
#print axioms physical_boundary_Ward
end AdS5CFT4.Protected.RS5
