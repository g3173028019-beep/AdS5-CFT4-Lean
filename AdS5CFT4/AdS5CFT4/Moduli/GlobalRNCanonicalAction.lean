import AdS5CFT4.Moduli.GlobalRNBolt
/-! Actual Neumann electromagnetic boundary term for the fixed
Lorentzian charge ensemble. The imaginary Euclidean potential and
electric field give the sign of the bilinear flux term; this plus
the independently matched bulk+GH action yields βF, not by defining
an action to equal the thermodynamic free energy. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Real Filter Set Black Black.Ix MeasureTheory
open scoped Topology Interval

def electricLegendreBoundary(L G H a β c:ℝ):ℝ:=
    -(β*(2*Real.pi^2))/(16*Real.pi*G)*
      (sqrt (edgeGram L (mass L H a) a c).det/sqrt (lapse L (mass L H a) a c))*
      (wickRaised L (mass L H a) H a c r v*wickPotential H a c).re

theorem actual_electric_boundary {L G H a c:ℝ}(Lp:0<L)(Gp:0<G)(Hp:0<H)(hc:H<c)
    (h:0≤horizonBracket L H a)(β:ℝ):
    electricLegendreBoundary L G H a β c=β*chargeCanonical G a*Charge.phi H a c:=by
  have cp:=Hp.trans hc
  have fp:=exterior_positive Lp Hp hc h
  have nz:(lapse L (mass L H a) a c:ℂ)≠0:=by exact_mod_cast fp.ne'
  have E:wickRaised L (mass L H a) H a c r v=Complex.I*(Charge.fluxE a c:ℂ):=by
    unfold wickRaised
    simp [actual_wick_field cp,Charge.electric,Global.eDiag,nz]
  have P:Complex.I*(Charge.fluxE a c:ℂ)*(Complex.I*(Charge.phi H a c:ℂ))=
      ((-Charge.fluxE a c*Charge.phi H a c:ℝ):ℂ):=by
    push_cast
    linear_combination ((Charge.fluxE a c:ℂ)*(Charge.phi H a c:ℂ))*Complex.I_sq
  unfold electricLegendreBoundary
  rw [(actual_gram_volumes cp fp).2,E,wickPotential,P,Complex.ofReal_re]
  unfold chargeCanonical Charge.fluxE
  field_simp [Gp.ne',cp.ne',(sqrt_pos.mpr fp).ne',Real.pi_ne_zero] <;>ring

def fixedChargeActionDifference(L G H a β c:ℝ):ℝ:=
    actionDifference L G H a β c+electricLegendreBoundary L G H a β c

theorem actual_boundary_limit {L G H a:ℝ}(Lp:0<L)(Gp:0<G)(Hp:0<H)
    (h:0≤horizonBracket L H a)(β:ℝ):
    Tendsto (electricLegendreBoundary L G H a β) atTop
      (𝓝 (β*chemR L H a*chargeR L G a)):=by
  have P:=actual_chem_source Lp Hp a
  have h0:Charge.phi H a H=0:=by unfold Charge.phi;ring
  rw [h0] at P
  have Q:=(P.const_mul L).const_mul (β*chargeCanonical G a)
  have E:β*chargeCanonical G a*(L*chemR L H a)=β*chemR L H a*chargeR L G a:=by unfold chargeR;ring
  rw [E] at Q
  apply Q.congr'
  filter_upwards [eventually_gt_atTop H] with c hc
  rw [actual_electric_boundary Lp Gp Hp hc h β]
  field_simp [Lp.ne'] <;>ring

theorem actual_canonical_action_limit {L G H a:ℝ}(Lp:0<L)(Gp:0<G)(Hp:0<H)
    (h:0≤horizonBracket L H a)(β:ℝ):
    Tendsto (fixedChargeActionDifference L G H a β) atTop (𝓝 (β*canonicalFree L G H a)):=by
  have Q:=(actual_grand_action_limit Lp Gp Hp h β).add (actual_boundary_limit Lp Gp Hp h β)
  convert Q using 1
  · rfl
  · unfold grandFree;ring

/-- All actually constructed subcritical equal-temperature saddles
also have equal canonical Euclidean action limits at their common
regular period, not merely equal E−TS. -/
theorem equal_canonical_actions {L G a:ℝ}(Lp:0<L)(Gp:0<G)
    (cp:0<scaledCharge L a)(c1:scaledCharge L a<1/135):
    ∃s l β:ℝ,0<s ∧ s<l ∧ 0<β ∧
      β=(temperature L s a)⁻¹ ∧ β=(temperature L l a)⁻¹ ∧
      Tendsto (fixedChargeActionDifference L G s a β) atTop
        (𝓝 (β*canonicalFree L G s a)) ∧
      Tendsto (fixedChargeActionDifference L G l a β) atTop
        (𝓝 (β*canonicalFree L G s a)):=by
  obtain ⟨s,l,sp,sl,tS,tL,Teq,Feq,_⟩:=every_nonzero_subcritical_charge Lp Gp cp c1
  have lp:=sp.trans sl
  have hS:0≤horizonBracket L s a:=by
    unfold temperature at tS
    exact ((div_pos_iff_of_pos_right (by positivity : 0<2*Real.pi*s)).mp tS).le
  have hL:0≤horizonBracket L l a:=by
    unfold temperature at tL
    exact ((div_pos_iff_of_pos_right (by positivity : 0<2*Real.pi*l)).mp tL).le
  refine ⟨s,l,(temperature L s a)⁻¹,sp,sl,inv_pos.mpr tS,rfl,congrArg Inv.inv Teq,
    actual_canonical_action_limit Lp Gp sp hS _,?_⟩
  rw [Feq]
  exact actual_canonical_action_limit Lp Gp lp hL _

#print axioms actual_electric_boundary
#print axioms actual_canonical_action_limit
#print axioms equal_canonical_actions
end AdS5CFT4.Moduli.Global.RN
