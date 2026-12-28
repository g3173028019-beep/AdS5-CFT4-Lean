import AdS5CFT4.Gauge.CartanDualBasis
import AdS5CFT4.Gauge.CartanDualParent
/-! Explicit equality of the true original coordinate parent
action (including the B₂∧dF multiplier and its removed
boundary derivative) and the independently checked Hodge
first-variation functional. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanDual
open CartanChiral (One Two wedge5)
open AdS5CFT4.Protected.KK.ThreeForm (starA)

theorem actual_coordinate_parent(a g κ:ℝ)(A:One)(Fother B F:Two)(DB DF:Three):
    parent a g (c2 F) (c3 (H κ A Fother DB))=
      -w23 (c2 F) (starA a 2 (c2 F))/(2*(g:ℂ))+
        ((κ*wedge5 A Fother F+w23r B (d2 DF)-dTop (pair4Jet B F DB DF):ℝ):ℂ):=by
  unfold parent
  rw [actual_basis_pair,actual_parent_boundary_split]
  push_cast
  ring

theorem actual_coordinate_dual {a g κ:ℝ}(ha:a≠0)(gp:0<g)(A:One)(Fother B F:Two)(DB DF:Three)
    (R:relation a g (c2 F) (c3 (H κ A Fother DB))):
    dual a g (c3 (H κ A Fother DB))=
      -w23 (c2 F) (starA a 2 (c2 F))/(2*(g:ℂ))+
        ((κ*wedge5 A Fother F+w23r B (d2 DF)-dTop (pair4Jet B F DB DF):ℝ):ℂ):=by
  rw [←actual_equivalent_action ha gp R,actual_coordinate_parent]

#print axioms actual_coordinate_parent
#print axioms actual_coordinate_dual
end AdS5CFT4.Gauge.CartanDual
