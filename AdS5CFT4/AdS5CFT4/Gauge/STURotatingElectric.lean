import AdS5CFT4.Gauge.STURotatingB4Jet
import AdS5CFT4.Gauge.STURotatingHodge
/-! Electric components of the rotating uplift in the orientation used here. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUUplift.Rot
open Real AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.STUShock
open scoped BigOperators
variable {L h r:ℝ}{ell μ:Charge}
theorem scalar_jet (rp:0<r)(ell:Charge)(i:Fin 3):
    HasDerivAt (fun u=>scalarX (qOf ell) u i)
      (2*r*scalarX (qOf ell) r i*(c (qOf ell) r/3-w (qOf ell) r i)) r:=by
  unfold scalarX
  apply (((root_jet rp (q_nonneg ell)).pow 2).div (B_jet (qOf ell) r i)
    (Bpos rp (q_nonneg ell) i).ne').congr_deriv
  unfold w
  norm_num
  field_simp [(Bpos rp (q_nonneg ell) i).ne'] <;>ring
def scalarSlot(ell:Charge)(L h r:ℝ)(i:Fin 3):ℝ:=
  L/2*(scalarX (qOf ell) r i)⁻¹*hodgeDr ell L h r*deriv (fun u=>scalarX (qOf ell) u i) r
def electricSlot(ell:Charge)(L h r:ℝ)(i:Fin 3):ℝ:=
  L^2/2*(scalarX (qOf ell) r i)⁻¹^2*hodgeF ell L h r i
def volumeSlot(ell:Charge)(L h r:ℝ)(μ:Charge):ℝ:=
  2/L*(∑i:Fin 3,((scalarX (qOf ell) r i)^2*μ i^2-STUUplift.delta (qOf ell) r μ*scalarX (qOf ell) r i))*
    vol5 ell L h r
theorem measured_scalar_slot (lp:0<L)(rp:0<r)
    (dp:0<AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r)(i:Fin 3):
    scalarSlot ell L h r i=
      AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r/L^4*(w (qOf ell) r i-c (qOf ell) r/3):=by
  unfold scalarSlot
  rw [measured_star_dr lp rp ell dp,(scalar_jet rp ell i).deriv]
  field_simp [lp.ne',rp.ne',(scalar_pos rp (q_nonneg ell) i).ne'] <;>ring
theorem measured_electric_slot (lp:0<L)(hp:0<h)(rp:0<r)
    (pos:∀i,0≤ell i)(dp:0<AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r)(i:Fin 3):
    electricSlot ell L h r i=ell i/boost ell L h:=measured_star_electric lp hp rp ell pos dp i
theorem measured_mixed_time (lp:0<L)(hp:0<h)(rp:0<r)
    (pos:∀i,0≤ell i)(dp:0<AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r)(i:Fin 3):
    scalarSlot ell L h r i+electricSlot ell L h r i*nonrotGauge (qOf ell) L h r i=
      bcoef ell L r i-(mass ell h/L^4+AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r*c (qOf ell) r/(3*L^4)):=by
  rw [measured_scalar_slot lp rp dp,measured_electric_slot lp hp rp pos dp,gauge_value lp hp rp ell pos]
  unfold bcoef boost AdS5CFT4.Moduli.STU.D w
  have M:=mass_pos ell hp
  have R:=Bpos rp (q_nonneg ell) i
  field_simp [lp.ne',R.ne',(sqrt_pos.mpr M).ne']
  rw [sq_sqrt M.le]
  unfold B qOf;ring
theorem true_sphere_tangent_time (lp:0<L)(hp:0<h)(rp:0<r)
    (pos:∀i,0≤ell i)(dp:0<AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r)(dlam:Charge)
    (tangent:∑i:Fin 3,dlam i=0):
    (∑i:Fin 3,dlam i*(scalarSlot ell L h r i+electricSlot ell L h r i*nonrotGauge (qOf ell) L h r i))=
      ∑i:Fin 3,dlam i*bcoef ell L r i:=by
  simp_rw [measured_mixed_time lp hp rp pos dp,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,tangent,zero_mul,sub_zero]
/- Actual measured five-volume term from the scalar combination. -/
theorem section_poly (rp:0<r)(ell:Charge)(i:Fin 3):
    rootP (qOf ell) r^2*((scalarX (qOf ell) r i)^2-
      scalarX (qOf ell) r i*(∑j:Fin 3,scalarX (qOf ell) r j))=
      -(bsum (qOf ell) r-B (qOf ell) r i):=by
  have R:=root_pos (qOf ell) r
  have B0:=Bpos rp (q_nonneg ell) 0
  have B1:=Bpos rp (q_nonneg ell) 1
  have B2:=Bpos rp (q_nonneg ell) 2
  unfold scalarX bsum
  fin_cases i <;>norm_num [Fin.sum_univ_three]
  all_goals field_simp [B0.ne',B1.ne',B2.ne'] 
  all_goals ring_nf
  all_goals rw [root_six rp (q_nonneg ell)]
  all_goals unfold P
  all_goals ring
theorem actual_external_slot (lp:0<L)(rp:0<r)
    (dp:0<AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r):
    volumeSlot ell L h r μ= -(∑i:Fin 3,μ i^2*(2*r*(bsum (qOf ell) r-B (qOf ell) r i)/L^4)):=by
  unfold volumeSlot STUUplift.delta
  rw [actual_volume5 lp rp ell dp]
  have E:(∑i:Fin 3,((scalarX (qOf ell) r i)^2*μ i^2-
      (∑j:Fin 3,scalarX (qOf ell) r j*μ j^2)*scalarX (qOf ell) r i))*rootP (qOf ell) r^2=
      ∑i:Fin 3,μ i^2*(rootP (qOf ell) r^2*((scalarX (qOf ell) r i)^2-
        scalarX (qOf ell) r i*(∑j:Fin 3,scalarX (qOf ell) r j))):=by
    norm_num [Fin.sum_univ_three];ring
  calc
    _=(2*r/L^4)*((∑i:Fin 3,((scalarX (qOf ell) r i)^2*μ i^2-
        (∑j:Fin 3,scalarX (qOf ell) r j*μ j^2)*scalarX (qOf ell) r i))*rootP (qOf ell) r^2):=by ring
    _=_:=by rw [E];simp_rw [section_poly rp ell];norm_num [Fin.sum_univ_three];ring
/- The scalar and electric terms in the time/angular two-slot sum
are measured using the same orientation and actual field definitions.
The resulting signs are part of this component-level identity, not
an assertion of a sign error in another convention. -/
theorem true_electric_G5_components (lp:0<L)(hp:0<h)(rp:0<r)
    (pos:∀i,0≤ell i)(dp:0<AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r)(dlam:Charge)
    (tangent:∑i:Fin 3,dlam i=0):
    volumeSlot ell L h r μ= -deriv (fun u=>throatBt ell L u μ) r ∧
    (∀i,electricSlot ell L h r i=ell i/boost ell L h) ∧
    (∑i,dlam i*(scalarSlot ell L h r i+electricSlot ell L h r i*nonrotGauge (qOf ell) L h r i))=
      ∑i,dlam i*bcoef ell L r i:=by
  refine ⟨?_,fun i=>measured_electric_slot lp hp rp pos dp i,true_sphere_tangent_time lp hp rp pos dp dlam tangent⟩
  rw [(measured_radial_Bt_jet lp rp ell μ).deriv]
  exact actual_external_slot lp rp dp
#print axioms measured_mixed_time
#print axioms true_electric_G5_components
end AdS5CFT4.Gauge.STUUplift.Rot
