import AdS5CFT4.Moduli.GlobalRNAretakisJets
/-! A different actual massive neutral s-wave. A tuned mass is
necessary for the second radial combination to be exactly conserved;
unlike a generic massless mode the first combination is now driven. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN.Aretakis
open Filter Set
open scoped Topology

def solvesMassive (L H a mass2:ℝ)(U:ScalarJet):Prop:=
    ∀ t s,0<s → physicalWave L H a U.u t s=mass2*U.u t s

theorem massive_waveJet {L H a mass2:ℝ}{U:ScalarJet}(S:solvesMassive L H a mass2 U)
    (t:ℝ){s:ℝ}(sp:0<s):waveJet L H a U t s=mass2*U.u t s:=
  (actual_s_wave L H a U t sp).symm.trans (S t s sp)

theorem massive_first_driven {L H a mass2:ℝ}{U:ScalarJet}
    (Lp:0<L)(Hp:0<H)(ex:RN.extreme L H a)(S:solvesMassive L H a mass2 U)(t:ℝ):
    HasDerivAt (horizonCharge H U) (mass2*U.u t H) t:=by
  have W:=massive_waveJet S t Hp
  have X:=RN.actual_extreme_horizon Lp Hp ex
  unfold waveJet at W
  rw [X.1,X.2.1] at W
  simp at W
  have D:=((U.secondRV t H).const_mul 2).add ((U.firstV t H).const_mul (3/H))
  exact D.congr_deriv W

theorem massive_second_driven {L H a mass2:ℝ}{U:ScalarJet}
    (Lp:0<L)(Hp:0<H)(ex:RN.extreme L H a)(S:solvesMassive L H a mass2 U)(t:ℝ):
    HasDerivAt (secondCharge H U) ((mass2-(8/H^2+24/L^2))*U.dr t H) t:=by
  have X:=RN.actual_extreme_horizon Lp Hp ex
  have E:waveJet L H a U t=ᶠ[𝓝 H](fun y=>mass2*U.u t y):=by
    filter_upwards [eventually_gt_nhds Hp] with y yp
    exact massive_waveJet S t yp
  have W:=(actual_wave_radial_jet L H a U t Hp).deriv
  rw [E.deriv_eq,((U.firstR t H Hp).const_mul mass2).deriv,X.1,X.2.1,X.2.2] at W
  simp at W
  have J:=(((U.thirdRRV t H).const_mul 2).add
      ((U.secondRV t H).const_mul (3/H))).sub ((U.firstV t H).const_mul (3/H^2))
  apply J.congr_deriv
  linarith

theorem tuned_second_conserved {L H a mass2:ℝ}{U:ScalarJet}
    (Lp:0<L)(Hp:0<H)(ex:RN.extreme L H a)(S:solvesMassive L H a mass2 U)
    (tune:mass2=8/H^2+24/L^2)(t:ℝ):
    secondCharge H U t=secondCharge H U 0:=by
  have D (v:ℝ):HasDerivAt (secondCharge H U) 0 v:=by
    simpa [tune] using massive_second_driven Lp Hp ex S v
  have E:EqOn (secondCharge H U) (fun _=>secondCharge H U 0) univ:=
    isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
      (fun y _=>(D y).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _) (fun y _=>by rw [(D y).deriv,deriv_const])
      (mem_univ (0:ℝ)) rfl
  exact E (mem_univ t)

theorem physical_tuning_radius {L H k:ℝ}(Lp:0<L)(Hp:0<H):
    k*(k+4)/L^2=8/H^2+24/L^2 ↔
      24<k*(k+4) ∧ H^2=L^2*8/(k*(k+4)-24):=by
  have HL:0<L^2:=by positivity
  have HS:0<H^2:=by positivity
  constructor
  · intro e
    have Q:k*(k+4)-24=8*L^2/H^2:=by
      field_simp [Lp.ne',Hp.ne'] at e ⊢
      linarith
    have P:24<k*(k+4):=sub_pos.mp (Q ▸ (by positivity:0<8*L^2/H^2))
    refine ⟨P,?_⟩
    rw [Q]
    field_simp [Lp.ne',Hp.ne']
  · rintro ⟨q,h⟩
    have P:k*(k+4)-24≠0:=(sub_pos.mpr q).ne'
    field_simp [Lp.ne',Hp.ne'] at ⊢
    have E: H^2*(k*(k+4)-24)=8*L^2:=by
      rw [h]
      field_simp [P] <;> ring
    linarith

theorem degree_four_at_equal_radius {L a:ℝ}{U:ScalarJet}
    (Lp:0<L)(ex:RN.extreme L L a)(S:solvesMassive L L a (32/L^2) U)(t:ℝ):
    secondCharge L U t=secondCharge L U 0:=by
  refine tuned_second_conserved Lp Lp ex S ?_ t
  ring

#print axioms massive_second_driven
#print axioms tuned_second_conserved
#print axioms physical_tuning_radius
#print axioms degree_four_at_equal_radius
end AdS5CFT4.Moduli.Global.RN.Aretakis
