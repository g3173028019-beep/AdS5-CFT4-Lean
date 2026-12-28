import AdS5CFT4.Gauge.HYEinsteinJet
/-! # Independently contracted two required physical Christoffel columns
The expressions below are computed from the original local metric jets.
The reduced columns avoid recomputing a 5⁵ symbolic expansion in every
Ricci component and are checked componentwise by the kernel.
-/
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.EJ
def cols (r F D z:ℝ) (k i j:Nat):Grad→ℝ:=
  ![if (k=0 ∧ j=i) then -r
      else if (k=1 ∧ j=i) then -r*(r^2-1/r^2)
      else if (k=i ∧ j=1) then 1/r else 0,
    if (k=0 ∧ j=4) then -(z+1)*(D*r^2+2*F*r+1)/2
      else if (k=1 ∧ j=4) then -(z+1)*(D*r^5-D*r+2*F*r^4-2*F+r^3)/(2*r)
      else if (k=4 ∧ j=0) then (z-1)/(2*r^4)
      else if (k=4 ∧ j=1) then (D*r^2*(z+1)+z-1)/(2*r^2) else 0,
    if (k=1 ∧ (j=2 ∨ j=3)) then -r*(F*r*(1+z)-z)
      else if ((k=2 ∨ k=3) ∧ j=0) then -F*(z-1)*(z+1)/(2*r^4)
      else if ((k=2 ∨ k=3) ∧ j=1) then -F*(z+1)*(D*r^2*(z+1)+z-1)/(2*r^2) else 0]
end AdS5CFT4.Gauge.FluidGravity.EJ
