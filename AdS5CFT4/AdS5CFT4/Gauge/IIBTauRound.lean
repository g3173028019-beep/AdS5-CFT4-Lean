import AdS5CFT4.Gauge.IIBTauCurrent
import AdS5CFT4.Gauge.IIBRoundUplift
/-! Arbitrary external metric and arbitrary x-dependent axion/dilaton
on the literal round internal S5 patch. The complete retained 10d
field equations are equivalent to the 5d canonical Einstein
equation, dilaton equation and genuine axionic weighted-current
conservation (under the stated local derivatives/signature).
Fixed F5, no G3, no additional KK matter implied. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.Round
open Matrix Real Set
open scoped BigOperators
set_option maxRecDepth 3000
open AdS5CFT4.Gauge.IIBProduct
open AdS5CFT4.Moduli.IIB
open AdS5CFT4.Moduli.IIB.RR

theorem actual_round_tau_uplift(A:Patch)(x:X)(ha:x∈A.U)
    (E:OrientedFrame (A.g x) flat5){L:ℝ}(lp:0<L)(y:X)(φ χ:X→ℝ)
    (dA:∀i j,DifferentiableAt ℝ (fun z=>A.g z i j) x):
    ((tenEinsteinTau A (patch L lp) (x,y) E.E (internalFrame L lp y).E L φ χ ∧
      tenTauScalars A (patch L lp) (x,y) φ χ) ↔
      (externalEinsteinTau A x L φ χ ∧ externalTauScalars A x φ χ)) ∧
    HodgePair (F5 (4/L)) (F5 (4/L)) ∧ extDeriv (actualF5 A (patch L lp) (4/L)) (x,y)=0 ∧
    actualF5 A (patch L lp) (4/L) (x,y) (leftVec E.E)=-(4/L) ∧
    actualF5 A (patch L lp) (4/L) (x,y) (rightVec (internalFrame L lp y).E)=4/L:=
  universal_tau_product A (patch L lp) (x,y) ha (by trivial) E (internalFrame L lp y) lp
    (actual_round_internal lp y) φ χ dA (round_field_differentiable lp y)

theorem actual_canonical_round_tau(A:Patch)(x:X)(ha:x∈A.U)
    (E:OrientedFrame (A.g x) flat5){L:ℝ}(lp:0<L)(y:X)(φ χ:X→ℝ)
    (dA:∀i j,DifferentiableAt ℝ (fun z=>A.g z i j) x)
    (hφ:∀i,DifferentiableAt ℝ (fun t=>φ (shift x i t)) 0)
    (hχ:∀i j,DifferentiableAt ℝ (fun t=>gradPart χ (shift x i t) j) 0):
    (tenEinsteinTau A (patch L lp) (x,y) E.E (internalFrame L lp y).E L φ χ ∧
      tenTauScalars A (patch L lp) (x,y) φ χ) ↔
      (canonicalStressEquation A x L φ χ ∧
        laplace A φ x=Real.exp (2*φ x)*gradDot A χ χ x ∧ axionCurrentDiv A φ χ x=0):=by
  rw [(actual_round_tau_uplift A x ha E lp y φ χ dA).1,canonical_trace_reversal A x ha lp φ χ]
  unfold externalTauScalars
  rw [axion_divergence_iff A φ χ x hφ hχ]

#print axioms actual_round_tau_uplift
#print axioms actual_canonical_round_tau
end AdS5CFT4.Gauge.IIBProduct.Round
