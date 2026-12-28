import AdS5CFT4.SUSY.InverseMellinDomain
import AdS5CFT4.SUSY.PositionIntegratedMellin

/-! # Four actual integrated 2222 strong-coupling position-space values
These integrate the true real inverse Mellin transform rather than
declaring its six-Gamma contour to be the original integrated functional. -/
noncomputable section
namespace AdS5CFT4.SUSY.StrongIntegrated

theorem measured_amp {M:Amp}(h:domain M):positionI M=(contour M).re :=
  inverse_bridge h.1.measurable h.2

theorem position_sugra:positionI sg=1/32:=by rw [measured_amp sg_domain,supergravity];norm_num

theorem position_marked (i j k:ℕ):positionI (marked i j k)= -(weight i j k)/2:=by
  rw [measured_amp (mark_domain i j k),mark_value];simp [Complex.mul_re];ring

theorem position_contacts (l:List Mark):positionI (evaluate l)=(momentSum l).re:=by
  rw [measured_amp (poly_domain l),(contact_action l).2]

theorem position_constant:positionI (marked 0 0 0)= -(1/40):=by rw [position_marked];norm_num [weight]
theorem position_Dfour:positionI quadratic= -(2/35):=by
  have Q:quadratic=evaluate S2:=by funext p q r;simp [quadratic,evaluate,S2,marked,rise];ring
  rw [measured_amp (Q.symm ▸ poly_domain S2),derivative_four_contact];norm_num
theorem position_Dsix:positionI cubic= -(4/35):=by
  have Q:cubic=evaluate S3:=by funext p q r;simp [cubic,evaluate,S3,marked,rise];ring
  rw [measured_amp (Q.symm ▸ poly_domain S3),derivative_six_contact];norm_num

#print axioms position_sugra
#print axioms position_contacts
#print axioms position_Dsix
end AdS5CFT4.SUSY.StrongIntegrated
