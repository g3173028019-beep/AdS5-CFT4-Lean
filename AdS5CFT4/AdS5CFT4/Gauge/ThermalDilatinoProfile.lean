import AdS5CFT4.Gauge.ThermalDilatinoRescale
import AdS5CFT4.SUSY.SchurIIBDilatinoMass
/-! Actual lowest positive IIB dilatino mass mL=3/2, neutral black
D3 static zero momentum. Integrate the original rescaled first-order
radial equation in an exact algebraic variable:
D=(r²+√(r⁴−H⁴))/H², φ_±=D^{±3/4}. The UV/horizon branch is
selected by the regular ingoing spin-frame calculation separately. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalDilatino
open Real Filter Set
open AdS5CFT4.Moduli.Black (lapse)
open scoped Topology

def disc(H r:ℝ):ℝ:=r^4-H^4
def base(H r:ℝ):ℝ:=(r^2+Real.sqrt (disc H r))/H^2
def plus(H r:ℝ):ℝ:=fourth (base H r)^3
def minus(H r:ℝ):ℝ:=(plus H r)⁻¹
def mass(L:ℝ):ℝ:=AdS5CFT4.SUSY.IIBSpin.lightMass 0 L

theorem physical_mass (L:ℝ):mass L=3/(2*L):=by
  unfold mass AdS5CFT4.SUSY.IIBSpin.lightMass
  norm_num;ring
theorem disc_pos {H r:ℝ}(hh:0<H)(hr:H<r):0<disc H r:=
  sub_pos.mpr (pow_lt_pow_left₀ hr hh.le (by decide :4≠0))
theorem base_pos {H r:ℝ}(hh:0<H)(hr:H≤r):0<base H r:=by
  unfold base
  exact div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hh.trans_le hr)) (Real.sqrt_nonneg _)) (sq_pos_of_pos hh)
theorem plus_pos {H r:ℝ}(hh:0<H)(hr:H≤r):0<plus H r:=pow_pos (fourth_pos (base_pos hh hr)) _
theorem horizon_values {H:ℝ}(hh:0<H):
    base H H=1 ∧ plus H H=1 ∧ minus H H=1:=by
  have A:base H H=1:=by simp [base,disc,hh.ne']
  have B:plus H H=1:=by simp [plus,A,fourth]
  exact ⟨A,B,by simp [minus,B]⟩

theorem sqrt_lapse_formula {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r):
    Real.sqrt (lapse L H r)=Real.sqrt (disc H r)/(L*r):=by
  have rp:=hh.trans hr
  have A:lapse L H r=disc H r/(L*r)^2:=by
    unfold lapse disc
    field_simp [hl.ne',rp.ne'] <;>ring
  rw [A,Real.sqrt_div (disc_pos hh hr).le,Real.sqrt_sq (mul_nonneg hl.le rp.le)]

theorem base_jet {H r:ℝ}(hh:0<H)(hr:H<r):
    HasDerivAt (base H) (2*r/Real.sqrt (disc H r)*base H r) r:=by
  have A:HasDerivAt (disc H) (4*r^3) r:=by
    unfold disc
    simpa using (hasDerivAt_pow 4 r).sub_const (H^4)
  have B:=A.sqrt (disc_pos hh hr).ne'
  have S:0<Real.sqrt (disc H r):=Real.sqrt_pos.mpr (disc_pos hh hr)
  unfold base
  apply (((hasDerivAt_pow 2 r).add B).div_const (H^2)).congr_deriv
  norm_num
  field_simp [hh.ne',S.ne'] <;>ring

theorem plus_jet {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r):
    HasDerivAt (plus H) (mass L/Real.sqrt (lapse L H r)*plus H r) r:=by
  have A:=fourth_jet (base_pos hh hr.le) rfl (base_jet hh hr)
  have C:0<Real.sqrt (disc H r):=Real.sqrt_pos.mpr (disc_pos hh hr)
  have B:0<base H r:=base_pos hh hr.le
  have S:0<fourth (base H r):=fourth_pos B
  rw [physical_mass,sqrt_lapse_formula hl hh hr]
  unfold plus
  apply (A.pow 3).congr_deriv
  norm_num
  field_simp [hl.ne',C.ne',B.ne',S.ne',(hh.trans hr).ne'] <;>ring

theorem minus_jet {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r):
    HasDerivAt (minus H) (-mass L/Real.sqrt (lapse L H r)*minus H r) r:=by
  unfold minus
  apply ((plus_jet hl hh hr).inv (plus_pos hh hr.le).ne').congr_deriv
  field_simp [(plus_pos hh hr.le).ne',(Real.sqrt_pos.mpr (exterior_positive hl hh hr)).ne'] <;>ring
#print axioms physical_mass
#print axioms sqrt_lapse_formula
#print axioms base_jet
#print axioms plus_jet
#print axioms minus_jet
end AdS5CFT4.Gauge.ThermalDilatino
