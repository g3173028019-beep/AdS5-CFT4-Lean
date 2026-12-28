import AdS5CFT4.Gauge.RNHelicalExteriorPositive
/-! Specialization of the helical eigenvalues to α = 1/(2√3). -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelicalExterior
open Real
def paperRadicand(q k:ℝ):ℝ:=4+4*q^4-4*k*q-4*k*q^3+q^2*(8+4*k^2)
def paperKappa(q k u:ℝ)(sign:ℝ):ℝ:=
  k^2-2*k*q*u^2-2*u^2*(2+q^2*(2-6*u^2)-sign*Real.sqrt (paperRadicand q k))
theorem discr_paper(q k:ℝ):discr q k=16*paperRadicand q k:=by
  unfold discr A paperRadicand
  rw [b_sq]
  ring
theorem paperRadicand_nn(q k:ℝ):0≤paperRadicand q k:=by
  have H:=discr_nn q k
  rw [discr_paper] at H
  linarith
theorem sqrt_discr(q k:ℝ):Real.sqrt (discr q k)=4*Real.sqrt (paperRadicand q k):=by
  rw [discr_paper,Real.sqrt_mul (by norm_num)]
  norm_num
theorem actual_paper_final(q k u:ℝ):
    k^2+12*q^2*u^4+u^2*(lamplus q k-8*(1+q^2))=paperKappa q k u 1 ∧
    k^2+12*q^2*u^4+u^2*(lamminus q k-8*(1+q^2))=paperKappa q k u (-1):=by
  unfold lamplus lamminus paperKappa A
  rw [sqrt_discr]
  constructor <;>ring
#print axioms actual_paper_final
end AdS5CFT4.Gauge.RNHelicalExterior
