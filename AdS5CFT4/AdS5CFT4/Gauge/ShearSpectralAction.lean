import AdS5CFT4.Gauge.HotShearAction
import AdS5CFT4.Gauge.ShearSpectralInverse
import AdS5CFT4.Moduli.D3BoundaryFluid
/-! # Original Einstein kinetic measure in stretched frequency coordinates
Use e^{iQτ} after going from ingoing time to Schwarzschild time and Wick
rotating. This computation keeps the true blackening factor and tensor
action normalization. Reduced action is per Fourier amplitude and omits
the universal 1/2 removed when taking its second source variation. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral
open Real Set AdS5CFT4.Moduli.Black
open scoped Topology
theorem real_time {P:HotShear.Jet} (hl:0<P.L) (hr:0<P.r) (hf:P.F≠0) (t u:ℝ):
    HotShear.scalarChange {P with v1:=t,r1:=u-t/P.F}= -(P.F*u^2-t^2/P.F)/2:=by
  rw [HotShear.scalar_change {P with v1:=t,r1:=u-t/P.F} hl hr];dsimp only;field_simp [hf] <;>ring
def euclideanDensity (L H Q r D A:ℝ):=(r/L)^3*(lapse L H r*D^2+Q^2/lapse L H r*A^2)
def radial (L Q y:ℝ):=L^2*Q/y
def horizonQ (L H Q:ℝ):=L^2*Q/H
theorem r_to_y {L H Q v:ℝ} (hl:0<L) (hh:0<H) (hq:0<Q) (hv:v∈Ioo 0 (horizonQ L H Q)) (A D:ℝ):
   let f:=black (v/horizonQ L H Q)
   L^2*Q/v^2*euclideanDensity L H Q (radial L Q v) (-(v^2/(L^2*Q))*D) A
     = L^3*Q^4/v^3*(f*D^2+A^2/f):=by
  have q:0<horizonQ L H Q:=by unfold horizonQ;positivity
  have b:=bpos (s:=v/horizonQ L H Q) ⟨div_nonneg hv.1.le q.le,(div_lt_one q).mpr hv.2⟩
  have e:lapse L H (radial L Q v)=(radial L Q v)^2/L^2*black (v/horizonQ L H Q):=by
    unfold lapse radial black horizonQ;field_simp [hl.ne',hh.ne',hq.ne',hv.1.ne'] <;>ring
  unfold euclideanDensity;rw [e];dsimp only;unfold radial
  field_simp [hl.ne',hq.ne',hv.1.ne',b.ne'] <;>ring
def wtOpt (q x:ℝ):=1/(y q x)^3
theorem physical_density {L H Q x:ℝ} (hl:0<L) (hh:0<H) (hq:0<Q) (hx:0<x) (A D:ℝ):
    let q:=horizonQ L H Q;let v:=y q x;let f:=black (v/q)
    f*(L^2*Q/v^2*euclideanDensity L H Q (radial L Q v) (-(v^2/(L^2*Q))*(D/f)) A)
     = L^3*Q^4*wtOpt q x*(D^2+A^2) := by
  dsimp only
  have q:0<horizonQ L H Q:=by unfold horizonQ;positivity
  have h:=(scaled_inverse q hx).1
  have b:=bpos (s:=y (horizonQ L H Q) x/horizonQ L H Q) ⟨div_nonneg h.1.le q.le,(div_lt_one q).mpr h.2⟩
  rw [r_to_y hl hh hq h];unfold wtOpt;field_simp [h.1.ne',b.ne'] <;>ring
theorem thermal_units {L H Q G:ℝ} (hl:0<L) (hh:0<H) (hq:0<Q):
    L^3*Q^4/(16*π*G)/(horizonQ L H Q)^4=pressure L H G ∧
    (6/5:ℝ)*pressure L H G=(2/5:ℝ)*Moduli.Black.energy L H G:=by
  unfold pressure Moduli.Black.energy horizonQ
  constructor
  · by_cases h:G=0
    · simp [h]
    · field_simp [hl.ne',hh.ne',hq.ne',h,pi_ne_zero] <;>ring
  · ring
#print axioms physical_density
#print axioms thermal_units
end AdS5CFT4.Gauge.ShearSpectral
