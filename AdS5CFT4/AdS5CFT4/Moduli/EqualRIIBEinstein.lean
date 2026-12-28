import AdS5CFT4.Moduli.EqualRKKCurvature
import AdS5CFT4.Moduli.EqualRFluxStress
/-! All ten orthonormal-frame components of the equal-R-charge
pure-electric IIB Einstein equation. Actual Hopf curvature,
constant-radius KK curvature, base RN/CP² Ricci, and self-dual
five-form contractions are independently derived. The only
remaining local geometric premises are that the supplied base
normal jets describe those actual RN and Hopf quotient charts,
and the canonical covariant Maxwell divergence. No arbitrary
STU consistent truncation or fully backreacted chart atlas claimed. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR
open Real IIB.RR Finset
open scoped BigOperators
abbrev DBjet:=Fin 5→Fin 5→Fin 5→Fin 5→ℝ
abbrev DCjet:=Fin 4→Fin 4→Fin 4→Fin 4→ℝ
abbrev DFjet:=Fin 5→Fin 5→Fin 5→ℝ

def joined:Ten→IX
  | .inl (.inl a)=>Fin.castAdd 5 a
  | .inl (.inr a)=>Fin.natAdd 5 (Fin.castSucc a)
  | .inr _=>9
theorem joined_bijective:Function.Bijective joined:=by
  constructor
  · exact (show ∀i j:Ten,joined i=joined j→i=j by decide)
  · exact (show ∀i:IX,∃j:Ten,joined j=i by decide)

private theorem ext_einstein(L E:ℝ)(DB:DBjet)(DC:DCjet)(DF:DFjet)
    (hB:∀a b:Fin 5,CircleKK.baseRicci DB a b=if a=b then extRicciDiag L E a else 0)(a b:Fin 5):
    tenRicci L E DB DC DF (.inl (.inl a)) (.inl (.inl b))=
      canonicalStress L E (joined (.inl (.inl a))) (joined (.inl (.inl b))) :=by
  unfold tenRicci
  rw [CircleKK.ricci_horizontal baseEta (Kcurv L E) _ _ (Kcurv_anti L E),baseRicci_product_left,
    hB,Kcontract_left,all_canonical_10d_stress]
  fin_cases a <;>fin_cases b <;>norm_num [joined,extRicciDiag,extContract,bgSign,eSign,Fin.ext_iff] <;>ring

private theorem cp_einstein(L E:ℝ)(DB:DBjet)(DC:DCjet)(DF:DFjet)
    (hC:∀a b:Fin 4,CircleKK.baseRicci DC a b=if a=b then 6/L^2 else 0)(a b:Fin 4):
    tenRicci L E DB DC DF (.inl (.inr a)) (.inl (.inr b))=
      canonicalStress L E (joined (.inl (.inr a))) (joined (.inl (.inr b))) :=by
  unfold tenRicci
  rw [CircleKK.ricci_horizontal baseEta (Kcurv L E) _ _ (Kcurv_anti L E),baseRicci_product_right,
    hC,Kcontract_right,all_canonical_10d_stress]
  fin_cases a <;>fin_cases b <;>norm_num [joined,bgSign,eSign,Fin.ext_iff] <;>ring

private theorem mixed_base_einstein(L E:ℝ)(DB:DBjet)(DC:DCjet)(DF:DFjet)(a:Fin 5)(b:Fin 4):
    tenRicci L E DB DC DF (.inl (.inl a)) (.inl (.inr b))=
      canonicalStress L E (joined (.inl (.inl a))) (joined (.inl (.inr b))) ∧
    tenRicci L E DB DC DF (.inl (.inr b)) (.inl (.inl a))=
      canonicalStress L E (joined (.inl (.inr b))) (joined (.inl (.inl a))) :=by
  have ne:joined (.inl (.inl a))≠joined (.inl (.inr b)):=by
    exact (show ∀a:Fin 5,∀b:Fin 4,joined (.inl (.inl a))≠joined (.inl (.inr b)) by decide) a b
  constructor
  · unfold tenRicci
    rw [CircleKK.ricci_horizontal baseEta (Kcurv L E) _ _ (Kcurv_anti L E),
      (baseRicci_product_mixed DB DC a b).1,(Kcontract_mixed L E a b).1,all_canonical_10d_stress]
    simp [ne]
  · unfold tenRicci
    rw [CircleKK.ricci_horizontal baseEta (Kcurv L E) _ _ (Kcurv_anti L E),
      (baseRicci_product_mixed DB DC a b).2,(Kcontract_mixed L E a b).2,all_canonical_10d_stress]
    simp [ne.symm]

private theorem fiber_einstein(L E:ℝ)(DB:DBjet)(DC:DCjet)(DF:DFjet):
    tenRicci L E DB DC DF (.inr ()) (.inr ())=canonicalStress L E 9 9:=by
  unfold tenRicci
  rw [CircleKK.ricci_vertical baseEta (Kcurv L E) _ _ (Kcurv_anti L E),Kcurv_square,all_canonical_10d_stress]
  norm_num [bgSign,eSign]
  ring

private theorem mixed_fiber_einstein(L E:ℝ)(DB:DBjet)(DC:DCjet)(DF:DFjet)
    (antiD:∀k a b,DF k a b= -DF k b a)(maxwell:∀a,∑i:Fin 5,extSign i*DF i a i=0)(a:Base):
    tenRicci L E DB DC DF (.inl a) (.inr ())=canonicalStress L E (joined (.inl a)) 9 ∧
    tenRicci L E DB DC DF (.inr ()) (.inl a)=canonicalStress L E 9 (joined (.inl a)):=by
  have ne:joined (.inl a)≠9:=by
    exact (show ∀a:Base,joined (.inl a)≠9 by decide) a
  constructor
  · unfold tenRicci
    rw [CircleKK.ricci_mixed_forward _ _ _ _ (productDF_anti DF antiD),Kdivergence_zero DF maxwell,
      all_canonical_10d_stress]
    simp [ne]
  · unfold tenRicci
    rw [CircleKK.ricci_mixed_reverse,Kdivergence_zero DF maxwell,all_canonical_10d_stress]
    simp [ne.symm]

theorem all_equal_charge_Einstein(L E:ℝ)(DB:DBjet)(DC:DCjet)(DF:DFjet)
    (hB:∀a b:Fin 5,CircleKK.baseRicci DB a b=if a=b then extRicciDiag L E a else 0)
    (hC:∀a b:Fin 4,CircleKK.baseRicci DC a b=if a=b then 6/L^2 else 0)
    (antiD:∀k a b,DF k a b= -DF k b a)(maxwell:∀a,∑i:Fin 5,extSign i*DF i a i=0)(i j:Ten):
    tenRicci L E DB DC DF i j=canonicalStress L E (joined i) (joined j):=by
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      cases i with
      | inl a=>
        cases j with
        | inl b=>exact ext_einstein L E DB DC DF hB a b
        | inr b=>exact (mixed_base_einstein L E DB DC DF a b).1
      | inr a=>
        cases j with
        | inl b=>exact (mixed_base_einstein L E DB DC DF b a).2
        | inr b=>exact cp_einstein L E DB DC DF hC a b
    | inr j=>
      cases j
      exact (mixed_fiber_einstein L E DB DC DF antiD maxwell i).1
  | inr i=>
    cases i
    cases j with
    | inl j=>exact (mixed_fiber_einstein L E DB DC DF antiD maxwell j).2
    | inr j=>cases j;exact fiber_einstein L E DB DC DF

/-- Actual separately verified RN and round-Hop fibration base
normal-jet identifications are explicit premises. From them and
Maxwell divergence, all selected nonlinear equal-charge ten-frame
Einstein entries match the actual F5 source. -/
theorem RN_Hopf_IIB_Einstein {L r H m a:ℝ}(lp:0<L)(rp:0<r)(fp:0<Charge.blackF L m a r)
    (x:V)(hx:dot x x=1)(B:AdaptedHorizontal x)
    (DB:DBjet)(DC:DCjet)(DF:DFjet)(DCfield:Fin 4→Fin 4→Fin 4→ℝ)
    (actualRN:∀i j:Fin 5,CircleKK.baseRicci DB i j=
      pullRN L r (Charge.blackF L m a r) (Black.ricci L (Charge.blackF L m a) r) i j)
    (actualRound:∀i j:Fin 4,CircleKK.ricci cpEta (cpF L) DC DCfield (.inl i) (.inl j)=
      IIB.quadricRicci IIB.sphereSign 1 x ((1/L) • B.E i) ((1/L) • B.E j))
    (antiD:∀k a b,DF k a b= -DF k b a)(maxwell:∀a,∑i:Fin 5,extSign i*DF i a i=0):
    (∀i j:Ten,tenRicci L (-Charge.fluxE a r) DB DC DF i j=
      canonicalStress L (-Charge.fluxE a r) (joined i) (joined j)) ∧
    HodgePair (canonicalFive L (-Charge.fluxE a r)) (canonicalFive L (-Charge.fluxE a r)):=by
  have hB(i j:Fin 5):CircleKK.baseRicci DB i j=
      if i=j then extRicciDiag L (-Charge.fluxE a r) i else 0:=by
    rw [actualRN,actual_RN_frame_Ricci (H:=H) lp rp fp]
    simp [extRicciDiag]
  have hC:=CP2_Ricci_from_round lp x hx B DC DCfield actualRound
  exact ⟨all_equal_charge_Einstein L _ DB DC DF hB hC antiD maxwell,canonical_five_selfdual L _⟩

#print axioms joined_bijective
#print axioms all_equal_charge_Einstein
#print axioms RN_Hopf_IIB_Einstein
end AdS5CFT4.Moduli.EqualR
