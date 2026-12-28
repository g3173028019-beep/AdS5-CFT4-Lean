import AdS5CFT4.Gauge.STULongChargeRead
import AdS5CFT4.Gauge.STULongAxionFourier
/-! The actual unequal-charge original STU background inserted into
the 3D static exterior. A,D,C and rho are not freely tuned here:
they are precisely the rescaled physical five-dimensional metric.
The dual axion slope is fixed by its independent conserved charge. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
def physicalBase(Q:Charge)(h u:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈STUHelicalExterior.ex):Base:=
  let M:=STUHelicalExterior.physicalData Q h u hp qp temp hu
  { A:=M.R^4*M.f
    D:=M.R^4*M.c^2/M.f
    C:=M.R^6
    ρ:=M.R^7*M.c
    Apos:=by positivity [M.Rpos,M.fpos]
    Dpos:=by positivity [M.Rpos,M.cpos,M.fpos]
    Cpos:=by positivity [M.Rpos]
    ρpos:=by positivity [M.Rpos,M.cpos]
    density:=by field_simp [M.fpos.ne'] <;>ring }
theorem physical_weight(Q:Charge){r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:N):
    coupling (Real.log (rootP Q r)) (lX Q i r)=(rootP Q r)^4*STUDC.gaugeWeight Q r i:=by
  unfold coupling STUDC.gaugeWeight
  rw [show 4*Real.log (rootP Q r)-2*lX Q i r=4*Real.log (rootP Q r)+(-2*lX Q i r) by ring,
    Real.exp_add,show (4:ℝ)*Real.log (rootP Q r)=Real.log ((rootP Q r)^4) by rw [Real.log_pow];norm_num,
    Real.exp_log (pow_pos (root_pos Q r) _)]
theorem physical_Y(Q:Charge){r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:N):
    Y (Real.log (rootP Q r)) (lX Q i r)=1/((rootP Q r)^4*STUDC.gaugeWeight Q r i):=by
  rw [reciprocal_coupling,physical_weight Q rp qp i,one_div]
theorem physical_freq_kernel(Q:Charge)(h u:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈STUHelicalExterior.ex)(i:N)(s k:ℂ):
    let M:=physicalBase Q h u hp qp temp hu
    (M.ρ*Y (Real.log (rootP Q (h/u))) (lX Q i (h/u)):ℂ)*
        (s^2/(M.A:ℂ)+k^2/(M.C:ℂ))=
      (cEF Q (h/u)/((rootP Q (h/u))*STUDC.gaugeWeight Q (h/u) i):ℝ)*
        (s^2/(fEF Q (horizonM Q h) 1 (h/u):ℂ)+k^2/((rootP Q (h/u):ℂ)^2)):=by
  dsimp only
  rw [physical_Y Q (div_pos hp hu.1) qp i]
  let M:=STUHelicalExterior.physicalData Q h u hp qp temp hu
  change ((M.R^7*M.c:ℝ):ℂ)*((1/(M.R^4*M.Z i):ℝ):ℂ)*
      (s^2/((M.R^4*M.f:ℝ):ℂ)+k^2/((M.R^6:ℝ):ℂ))=
      ((M.c/(M.R*M.Z i):ℝ):ℂ)*(s^2/(M.f:ℂ)+k^2/(M.R:ℂ)^2)
  push_cast
  field_simp [ofReal_ne_zero.mpr M.Rpos.ne',ofReal_ne_zero.mpr (M.Zpos i).ne',ofReal_ne_zero.mpr M.fpos.ne']
  <;>ring
#print axioms physical_weight
#print axioms physical_freq_kernel
end AdS5CFT4.Gauge.STULongDual
