import AdS5CFT4.Protected.HopfSpinorRRFive
/-! Local combined electric Clifford correction to the original
linear dilatino operator D−RR in the fixed charged Hopf coframe.
No diagonalization into generic separated charged harmonics and no
assertion of a complete 5d gyromagnetic effective action. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino.Hopf
open AdS5CFT4.SUSY.IIBSpin AdS5CFT4.Moduli.EqualR
open Real
/-- Subtract the very same round metric and F5 operator. The first
term is the exact metric Pauli contribution; the remaining two
pairs are the true raised RR five-form Clifford slots. -/
theorem actual_combined_electric(L E:ℝ):
 (metricDirac baseEta (Kcurv L E) actualCliff-rrContract (canonicalFive L E))-
 (metricDirac baseEta (Kcurv L 0) actualCliff-rrPhysical (4/L))=
 ((E/(4*sqrt 3):ℝ):ℂ) • (GA 0*GA 1*GS 0)-
 (Complex.I*(E/sqrt 3:ℝ)/8) • (cliffordForm N1+cliffordForm N2-cliffordForm M1-cliffordForm M2):=by
 rw [show (metricDirac baseEta (Kcurv L E) actualCliff-rrContract (canonicalFive L E))-
   (metricDirac baseEta (Kcurv L 0) actualCliff-rrPhysical (4/L))=
   (metricDirac baseEta (Kcurv L E) actualCliff-metricDirac baseEta (Kcurv L 0) actualCliff)-
   (rrContract (canonicalFive L E)-rrPhysical (4/L)) by abel]
 rw [true_external_metric_pauli,physical_RR_difference]
#print axioms actual_combined_electric
end AdS5CFT4.Protected.Dilatino.Hopf
