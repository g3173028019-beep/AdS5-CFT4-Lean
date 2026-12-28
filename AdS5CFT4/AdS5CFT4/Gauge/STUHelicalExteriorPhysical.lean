import AdS5CFT4.Gauge.STUHelicalExteriorPositive
/-! Actual STU radial metric/scalar/electric profile (L=1) and
strict high-momentum sufficient criterion from independent charges.
The cross-CS coefficient is evaluated at the horizon via a true
pointwise bound; not a fit to the near-horizon BF matrix. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalExterior
open Real Set AdS5CFT4.Moduli.STU
open scoped BigOperators
def ex:Set ℝ:=Ioo 0 1
theorem physical_f_pos {Q:Charge}{h u:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈ex):
    0<fEF Q (horizonM Q h) 1 (h/u):=by
  have C:0<cEF Q (h/u):=by unfold cEF;positivity [root_pos Q (h/u),hu.1]
  have B:=STURCurrentMode.black_positive hp qp temp ⟨hu.1.le,hu.2⟩
  have A:=STUTensor.actual_lapse_compact (Q:=Q) (L:=(1:ℝ)) (by norm_num) hp qp hu.1
  change 0<(1-u)*STUTensor.lapseC Q 1 h u at B
  rw [A] at B
  have U:0<u^2/h:=div_pos (sq_pos_of_pos hu.1) hp
  have E:0<fEF Q (horizonM Q h) 1 (h/u)/cEF Q (h/u):=by
    apply (mul_pos_iff_of_pos_left U).mp
    convert B using 1 <;>ring
  exact (div_pos_iff_of_pos_right C).mp E
def charge(Q:Charge)(h:ℝ)(i:Fin 3):ℝ:=2*sqrt (horizonM Q h*Q i)
def electric(Q:Charge)(h r:ℝ)(i:Fin 3):ℝ:=ED Q (horizonM Q h) 1 r i/cEF Q r
def physicalData (Q:Charge)(h u:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈ex):Data where
  R:=rootP Q (h/u)
  c:=cEF Q (h/u)
  f:=fEF Q (horizonM Q h) 1 (h/u)
  Z:=STUDC.gaugeWeight Q (h/u)
  Q:=charge Q h
  E:=electric Q h (h/u)
  Rpos:=root_pos Q (h/u)
  cpos:=by unfold cEF;positivity [root_pos Q (h/u),hu.1]
  fpos:=physical_f_pos hp qp temp hu
  Zpos:=fun i=>Real.exp_pos _
  charge:=by
    intro i
    have rp:0<h/u:=div_pos hp hu.1
    rw [STUDC.gaugeWeight_value rp qp i]
    unfold charge electric cEF ED AdS5CFT4.Moduli.STU.w
    field_simp [(root_pos Q (h/u)).ne',rp.ne',(Bpos rp qp i).ne',hu.1.ne',hp.ne'] <;>ring
theorem physical_sqrtZ {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    sqrt (STUDC.gaugeWeight Q r i)=B Q r i/rootP Q r^2:=by
  rw [STUDC.gaugeWeight_value rp qp i,
    show B Q r i^2/rootP Q r^4=(B Q r i/rootP Q r^2)^2 by ring]
  exact sqrt_sq (div_nonneg (Bpos rp qp i).le (sq_nonneg _))
-- Actual product of the three gauge weights follows det T=1.
theorem physical_kap_bracket {Q:Charge}{h u:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈ex)
    (i j l:Fin 3)(H:B Q (h/u) i*B Q (h/u) j*B Q (h/u) l=P Q (h/u)):
    kap (physicalData Q h u hp qp temp hu) i j l=charge Q h l/B Q (h/u) l:=by
  have rp:0<h/u:=div_pos hp hu.1
  have bp (i:Fin 3):0<B Q (h/u) i:=Bpos rp qp i
  have Y:=root_pos Q (h/u)
  have G0:0≤electric Q h (h/u) l:=by
    unfold electric ED AdS5CFT4.Moduli.STU.w cEF
    positivity [rp,Y,bp l]
  unfold kap
  change rootP Q (h/u)*abs (electric Q h (h/u) l)/
      (sqrt (STUDC.gaugeWeight Q (h/u) i)*sqrt (STUDC.gaugeWeight Q (h/u) j))=_
  rw [abs_of_nonneg G0,physical_sqrtZ rp qp i,physical_sqrtZ rp qp j]
  unfold electric charge ED AdS5CFT4.Moduli.STU.w cEF
  field_simp [Y.ne',rp.ne',(bp i).ne',(bp j).ne',(bp l).ne',hu.1.ne',hp.ne']
  have T:=root_six rp qp
  rw [←H] at T
  linear_combination sqrt (horizonM Q h*Q l)*T
theorem horizon_charge_bound {Q:Charge}{h u:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (hu:u∈ex)(i:Fin 3):
    charge Q h i/B Q (h/u) i≤charge Q h i/B Q h i:=by
  have rp:0<h/u:=div_pos hp hu.1
  have R:h<h/u:=(lt_div_iff₀ hu.1).mpr (by nlinarith only [mul_pos hp (sub_pos.mpr hu.2)])
  have B0:B Q h i≤B Q (h/u) i:=by
    unfold B
    nlinarith only [mul_nonneg (sub_nonneg.mpr R.le) (show 0≤h+h/u by linarith)]
  unfold charge
  exact div_le_div_of_nonneg_left (by positivity) (Bpos hp qp i) B0
def horizonBound(Q:Charge)(h:ℝ)(i:Fin 3):ℝ:=charge Q h i/B Q h i
def PhysicalHigh(Q:Charge)(h k:ℝ):Prop:=
  horizonBound Q h 2+horizonBound Q h 1<abs k ∧
  horizonBound Q h 2+horizonBound Q h 0<abs k ∧
  horizonBound Q h 1+horizonBound Q h 0<abs k
theorem actual_high {Q:Charge}{h u k:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈ex)(H:PhysicalHigh Q h k):
    strictHigh (physicalData Q h u hp qp temp hu) k:=by
  have A:=physical_kap_bracket hp qp temp hu 0 1 2 rfl
  have B0:=physical_kap_bracket hp qp temp hu 0 2 1 (by unfold P;ring)
  have C:=physical_kap_bracket hp qp temp hu 1 2 0 (by unfold P;ring)
  have X:=horizon_charge_bound hp qp hu (0:Fin 3)
  have Y:=horizon_charge_bound hp qp hu (1:Fin 3)
  have Z:=horizon_charge_bound hp qp hu (2:Fin 3)
  unfold strictHigh
  rw [A,B0,C]
  unfold PhysicalHigh horizonBound at H
  exact ⟨by linarith [H.1],by linarith [H.2.1],by linarith [H.2.2]⟩
#print axioms physicalData
#print axioms physical_kap_bracket
#print axioms actual_high
end AdS5CFT4.Gauge.STUHelicalExterior
