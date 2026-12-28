import AdS5CFT4.Gauge.CartanDualLocal
import AdS5CFT4.Gauge.CartanDualBardeen
/-! Actual coordinate parent multiplier: B₂∧dF₂ and its
literal boundary d(B₂∧F₂). The five-dimensional 2+3 shuffle
uses the same ordered exterior volume as the old Cartan CS
wedge; therefore H enters the first-order action with the
derived sign. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanDual
open CartanChiral (Idx One Two wedge4 wedge5)

def w23r(F:Two)(D:Three):ℝ:=
  F 0 1*D 2 3 4-F 0 2*D 1 3 4+F 0 3*D 1 2 4-F 0 4*D 1 2 3+
  F 1 2*D 0 3 4-F 1 3*D 0 2 4+F 1 4*D 0 2 3+
  F 2 3*D 0 1 4-F 2 4*D 0 1 3+F 3 4*D 0 1 2
def pair4Jet(B F:Two)(P Q:Three):Five:=fun s i j k l=>
  wedge4 (P s) F i j k l+wedge4 B (Q s) i j k l

theorem actual_BF_exterior(B F:Two)(P Q:Three):
    dTop (pair4Jet B F P Q)=w23r F (d2 P)+w23r B (d2 Q):=by
  unfold dTop pair4Jet w23r wedge4 d2
  ring

theorem actual_AFF_pair(A:One)(F G:Two):
    w23r G (w12 A F)=wedge5 A F G:=by
  unfold w23r w12 wedge5 wedge4
  ring

theorem actual_pair4_jet {B F:ℝ→Two}{t:ℝ}{P Q:Two}
    (JB:∀i j,HasDerivAt (fun s=>B s i j) (P i j) t)
    (JF:∀i j,HasDerivAt (fun s=>F s i j) (Q i j) t)(i j k l:Idx):
    HasDerivAt (fun s=>wedge4 (B s) (F s) i j k l)
      (wedge4 P (F t) i j k l+wedge4 (B t) Q i j k l) t:=by
  unfold wedge4
  apply (((((JB i j).mul (JF k l)).sub ((JB i k).mul (JF j l))).add
    ((JB i l).mul (JF j k))).add ((JB k l).mul (JF i j)) |>.sub
    ((JB j l).mul (JF i k)) |>.add ((JB j k).mul (JF i l))).congr_deriv
  ring

theorem actual_parent_boundary_split(κ:ℝ)(A:One)(Fother B F:Two)(DB DF:Three):
    κ*wedge5 A Fother F+w23r B (d2 DF)-dTop (pair4Jet B F DB DF)=
      -w23r F (H κ A Fother DB):=by
  rw [actual_BF_exterior,←actual_AFF_pair]
  unfold w23r H
  ring

#print axioms actual_BF_exterior
#print axioms actual_AFF_pair
#print axioms actual_pair4_jet
#print axioms actual_parent_boundary_split
end AdS5CFT4.Gauge.CartanDual
