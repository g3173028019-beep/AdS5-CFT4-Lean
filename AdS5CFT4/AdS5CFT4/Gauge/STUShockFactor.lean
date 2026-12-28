import AdS5CFT4.Gauge.STUTensorTemperature
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Genuine simple horizon root for the three independent electric charges.
The EF time is the physical boundary time; κ is the independently normalized
surface gravity, not a parameter chosen to match a chaos formula. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUShock
open Real AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.STUTensor
def kappa(Q:Charge)(L h:ℝ):ℝ:=2*π*Temp Q L h
def rs(Q:Charge)(h r:ℝ):ℝ:=
  r^4+(h^2+Q 0+Q 1+Q 2)*r^2-Q 0*Q 1*Q 2/h^2
def radialFactor(Q:Charge)(L h r:ℝ):ℝ:=
  (r+h)*rs Q h r/(L^2*r*rootP Q r^3)
theorem kappa_pos {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)
    (tp:0<Temp Q L h):0<kappa Q L h:=by unfold kappa;positivity
theorem Dfactor {Q:Charge}{h:ℝ}(hp:0<h)(r:ℝ):
    Moduli.STU.D Q (horizonM Q h) r=(r-h)*(r+h)*rs Q h r:=by
  unfold Moduli.STU.D horizonM P B rs
  field_simp [hp.ne'] <;>ring
theorem lapse_factor {Q:Charge}{L h r:ℝ}(lp:0<L)(hp:0<h)(rp:0<r):
    fEF Q (horizonM Q h) L r/cEF Q r=(r-h)*radialFactor Q L h r:=by
  unfold fEF cEF radialFactor
  rw [Dfactor hp]
  field_simp [lp.ne',rp.ne',(root_pos Q r).ne'] <;>ring
theorem root_jet {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    HasDerivAt (rootP Q) (rootP Q r*r*c Q r/3) r:=by
  apply ((((P_jet rp qp).log (Ppos rp qp).ne').div_const 6).exp).congr_deriv
  unfold rootP;field_simp [(Ppos rp qp).ne'] <;>ring
theorem radial_diff {Q:Charge}{L h r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i):
    DifferentiableAt ℝ (radialFactor Q L h) r:=by
  unfold radialFactor
  have A:DifferentiableAt ℝ (fun z=>(z+h)*rs Q h z) r:=by unfold rs;fun_prop
  have B:DifferentiableAt ℝ (fun z=>L^2*z*rootP Q z^3) r:=by
    exact ((differentiableAt_id.const_mul (L^2)).mul ((root_jet rp qp).differentiableAt.pow 3))
  exact A.div B (by positivity [root_pos Q r])
theorem factor_horizon {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i):
    radialFactor Q L h h=2*kappa Q L h:=by
  have R:HasDerivAt (Moduli.STU.D Q (horizonM Q h)) ((h-h)*(deriv (fun z=>(z+h)*rs Q h z) h)+1*((h+h)*rs Q h h)) h:=by
    have A:DifferentiableAt ℝ (fun z=>(z+h)*rs Q h z) h:=by unfold rs;fun_prop
    have E:=((hasDerivAt_id' h).sub_const h).mul A.hasDerivAt
    have H:∀ z,(z-h)*((z+h)*rs Q h z)=Moduli.STU.D Q (horizonM Q h) z:=by intro z;rw [Dfactor hp];ring
    convert E using 1
    · funext z;exact (H z).symm
    · ring
  have D0:=R.unique (D_jet hp qp (horizonM Q h))
  simp only [sub_self,zero_mul,one_mul,zero_add] at D0
  unfold radialFactor kappa Temp
  rw [←root_three hp qp, D0, DD]
  field_simp [lp.ne',hp.ne',(root_pos Q h).ne',pi_ne_zero] <;>ring
theorem factor_pos {Q:Charge}{L h r:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(tp:0<Temp Q L h)(hr:h≤r):
    0<radialFactor Q L h r:=by
  rcases eq_or_lt_of_le hr with eq|lt
  · subst r;rw [factor_horizon lp hp qp];positivity [kappa_pos lp hp qp tp]
  · have rp:=hp.trans lt
    have A:=actual_full_exterior lp hp lt qp ((physical_nonextremality_iff lp hp qp).mp tp)
    have F:0<fEF Q (horizonM Q h) L r:=by unfold fEF;positivity [root_pos Q r]
    have C:0<cEF Q r:=by unfold cEF;positivity [root_pos Q r]
    have J:=lapse_factor (Q:=Q) lp hp rp
    exact (mul_pos_iff_of_pos_left (sub_pos.mpr lt)).mp (J ▸ div_pos F C)
theorem warp_jet {Q:Charge}{L r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i):
    HasDerivAt (xEF Q L) (2*rootP Q r^2*r*c Q r/(3*L^2)) r:=by
  apply (((root_jet rp qp).pow 2).div_const (L^2)).congr_deriv
  norm_num;ring
#print axioms factor_horizon
#print axioms factor_pos
#print axioms warp_jet
end AdS5CFT4.Gauge.STUShock
