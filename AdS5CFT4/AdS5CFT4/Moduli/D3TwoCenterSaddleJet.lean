import AdS5CFT4.Moduli.D3TwoCenterSaddleGeometry
/-! Literal first Cartesian derivative at the balanced two-center
point, from the true multicenter differentiations. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCenter
open Multi

theorem actual_zero_cartesian_jet(h:ℝ){a b c d:ℝ}
    (ap:0<a)(bp:0<b)(cp:0<c)(dp:0<d)(balance:c/a^5=d/b^5)(i:Fin 6):
    HasDerivAt (fun t:ℝ=>multiWarp h (P a b) (Q c d) (0+t•transverseAxis i)) 0 0:=by
  have H:=d_warp h (P a b) (Q c d) 0 (zero_regular ap bp) i
  have G:grad (P a b) (Q c d) 0 i=0:=(actual_critical_hessian ap bp cp dp balance).1 i
  rw [G] at H
  exact H

#print axioms actual_zero_cartesian_jet
end AdS5CFT4.Moduli.TwoCenter
