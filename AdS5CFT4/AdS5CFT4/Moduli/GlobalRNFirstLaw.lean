import AdS5CFT4.Moduli.GlobalRNBoundaryUV
/-! Independent absolute UV-energy, actual flux, horizon geometry and
area agree under real two-parameter thermodynamic variations. The
continuous classical charge parameter is not a variation of an exact
integer quantum R charge. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Real Filter Set
open scoped Topology

theorem thermal_first_law {L G t:ℝ}(Lp:0<L)(Gp:0<G)
    {H a:ℝ→ℝ}{dH da:ℝ}(Hp:0<H t)(hH:HasDerivAt H dH t)(ha:HasDerivAt a da t):
    deriv (fun s=>excessEnergy L G (H s) (a s)) t=
      temperature L (H t) (a t)*deriv (fun s=>Global.areaEntropy G (H s)) t+
      chemR L (H t) (a t)*deriv (fun s=>chargeR L G (a s)) t:=by
  have A:(fun s=>Global.areaEntropy G (H s))=ᶠ[𝓝 t]
      (fun s=>Real.pi^2*(H s)^3/(2*G)):=by
    filter_upwards [show ∀ᶠ s in 𝓝 t,0<H s from hH.continuousAt (Ioi_mem_nhds Hp)] with s hs
    exact actual_entropy hs G
  have E:(fun s=>excessEnergy L G (H s) (a s))=
      (fun s=>3*Real.pi*mass L (H s) (a s)/(8*G)):=by
    funext s;exact relative_energy_exact Lp Gp _ _
  rw [A.deriv_eq,E]
  have ds:HasDerivAt (fun s=>Real.pi^2*(H s)^3/(2*G)) _ t:=((hH.pow 3).const_mul (Real.pi^2)).div_const (2*G)
  have dq:HasDerivAt (fun s=>chargeR L G (a s)) (L*(Real.pi*da/(4*G))) t:=
    ((ha.const_mul Real.pi).div_const (4*G)).const_mul L
  have dm:=((hH.pow 2).add ((hH.pow 4).div_const (L^2))).add
    ((ha.pow 2).div ((hH.pow 2).const_mul 3) (by change 3*(H t)^2≠0;positivity))
  have de:HasDerivAt (fun s=>3*Real.pi*mass L (H s) (a s)/(8*G)) _ t:=
    (dm.const_mul (3*Real.pi)).div_const (8*G)
  rw [ds.deriv,dq.deriv,de.deriv]
  simp only [temperature,horizonBracket,qSq,chemR,chemCanonical,Pi.pow_apply]
  field_simp [Lp.ne',Gp.ne',Hp.ne',Real.pi_ne_zero] <;>ring

/-- On the true classical black-hole family the thermodynamic
Helmholtz free energy at fixed canonical electric flux is E−TS.
The neutral reference energy is the common vacuum Casimir. -/
def canonicalFree(L G H a:ℝ):ℝ:=excessEnergy L G H a-temperature L H a*Global.areaEntropy G H
def grandFree(L G H a:ℝ):ℝ:=canonicalFree L G H a-chemR L H a*chargeR L G a

theorem canonical_free_actual {L G H:ℝ}(Lp:0<L)(Gp:0<G)(Hp:0<H)(a:ℝ):
    canonicalFree L G H a=Real.pi/(8*G)*(H^2-H^4/L^2+5*qSq a/H^2):=by
  unfold canonicalFree
  rw [relative_energy_exact Lp Gp,actual_entropy Hp]
  unfold mass temperature horizonBracket qSq
  field_simp [Lp.ne',Gp.ne',Hp.ne',Real.pi_ne_zero] <;>ring

theorem grand_free_actual {L G H:ℝ}(Lp:0<L)(Gp:0<G)(Hp:0<H)(a:ℝ):
    grandFree L G H a=Real.pi/(8*G)*(H^2-H^4/L^2-qSq a/H^2):=by
  rw [grandFree,canonical_free_actual Lp Gp Hp]
  unfold chemR chemCanonical chargeR chargeCanonical qSq
  field_simp [Lp.ne',Gp.ne',Hp.ne'] <;>ring

#print axioms thermal_first_law
#print axioms canonical_free_actual
#print axioms grand_free_actual
end AdS5CFT4.Moduli.Global.RN
