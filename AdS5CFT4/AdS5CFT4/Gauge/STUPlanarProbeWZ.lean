import AdS5CFT4.Gauge.STUPlanarProbeMetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Actual external RR component and co-rotating WZ primitive
at the charged internal pole. Original F5 uplift ansatz is
hep-th/9903214 Eq.(2.8); the dual part has at least three
angular legs and vanishes in this purely external pullback.
The mixed terms with angular dμ_i vanish on the fixed pole.
No independent guessed chemical shift in the WZ term. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUPlanarProbe
open Real Matrix Filter
open scoped Topology
def v5(q h r:ℝ):ℝ:=sqrt (abs ((diagonal (g5 q h r):Matrix (Fin 5) (Fin 5) ℝ).det))
theorem actual_volume {q h r:ℝ}(hq:0≤q)(hh:0<h)(hr:h<r):
    v5 q h r=root q r*r^3:=by
  have hp:0<r:=hh.trans hr
  have P:=root_pos hq hp
  have F:=exterior_pos hq hh hr
  have D:((diagonal (g5 q h r):Matrix (Fin 5) (Fin 5) ℝ).det)= -(root q r*r^3)^2:=by
    rw [det_diagonal]
    norm_num [Fin.prod_univ_succ,g5]
    field_simp [P.ne',F.ne'] <;>ring
  unfold v5
  rw [D,abs_neg,abs_of_nonneg (sq_nonneg _),sqrt_sq (by positivity)]

def extG5(q h r:ℝ):ℝ:=2*((∑i:Fin 3,X q r i^2*(axis i)^2)-
    Δ q r axis*(∑i:Fin 3,X q r i))*v5 q h r
theorem original_flux {q h r:ℝ}(hq:0≤q)(hh:0<h)(hr:h<r):
    extG5 q h r= -4*r^3:=by
  have P:=root_pos hq (hh.trans hr)
  unfold extG5
  rw [actual_volume hq hh hr,at_axis]
  norm_num [X,axis,Fin.sum_univ_three]
  field_simp [P.ne'] <;>ring
def Ct(h r:ℝ):ℝ:=r^4-h^4
theorem actual_Ct_jet {q h r:ℝ}(hq:0≤q)(hh:0<h)(hr:h<r):
    HasDerivAt (Ct h) (-extG5 q h r) r:=by
  rw [original_flux hq hh hr]
  apply ((hasDerivAt_pow 4 r).sub_const (h^4)).congr_deriv
  norm_num
theorem horizon_regular(h:ℝ):Ct h h=0:=by unfold Ct;ring
def lag(q h T r C ω:ℝ):ℝ:= -T*r^3*sqrt (E q h r ω)+T*(Ct h r+C*ω)
def momentum(q h T r C ω:ℝ):ℝ:=
    T*r^3*harm q r*(ω+A q h r)/sqrt (E q h r ω)+T*C
theorem actual_momentum {q h T r C ω:ℝ}(he:0<E q h r ω):
    HasDerivAt (lag q h T r C) (momentum q h T r C ω) ω:=by
  have A0:=((hasDerivAt_id' ω).add_const (A q h r)).pow 2
  have F:HasDerivAt (E q h r) (-2*harm q r*(ω+A q h r)) ω:=by
    apply ((A0.const_mul (harm q r)).const_sub (f q h r/harm q r)).congr_deriv
    norm_num
    ring
  have D:=F.sqrt he.ne'
  have G:=((hasDerivAt_id' ω).const_mul C).const_add (Ct h r)
  unfold lag momentum
  apply ((D.const_mul (-T*r^3)).add (G.const_mul T)).congr_deriv
  field_simp [(sqrt_pos.mpr he).ne'] <;>ring
/-- Nonrotating velocity = ω+μ in the horizon-regular gauge.
C is the angular WZ coefficient: its gauge-dependent value
drops out of the static co-rotating grand energy exactly. -/
theorem nonrotating_pullback(q h r ω C:ℝ):
    ω+(A q h r-μ q h)=(ω-μ q h)+A q h r ∧
    (Ct h r-μ q h*C)+C*ω=Ct h r+C*(ω-μ q h):=by constructor <;>ring
def nonrotLag(q h T r C ω:ℝ):ℝ:=lag q h T r C (ω-μ q h)
def grand(q h T r C ω:ℝ):ℝ:=
    let J:=momentum q h T r C (ω-μ q h)
    ω*J-nonrotLag q h T r C ω-μ q h*J
def potential(q h T r:ℝ):ℝ:=T*(r^3*sqrt (grandE q h r)-Ct h r)
theorem actual_grand(q h T r C:ℝ):
    grand q h T r C (μ q h)=potential q h T r:=by
  unfold grand nonrotLag potential lag grandE
  ring
theorem actual_horizon_zero {q h T:ℝ}(hq:0≤q)(hh:0<h):
    potential q h T h=0:=by
  unfold potential
  rw [actual_grand_norm hq hh hh,horizon_regular]
  simp
#print axioms actual_volume
#print axioms original_flux
#print axioms actual_momentum
#print axioms actual_grand
end AdS5CFT4.Gauge.STUPlanarProbe
