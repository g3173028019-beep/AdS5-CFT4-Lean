import AdS5CFT4.Gauge.CurrentHorizonLongitudinal
import AdS5CFT4.Gauge.TensorMomentumCanonical
/-! Original neutral Maxwell transverse potential and longitudinal
radial charge in static Schwarzschild time. These are physically
different weights W=s^-1 and W=s with s=H/r. The previously checked
complex EF rows, actual tortoise clock and radial coordinate
transformation are reused. Longitudinal interpretation as source
electric field requires nonzero spatial momentum; the charge
equation itself is algebraically meaningful at k=0. -/
noncomputable section
namespace AdS5CFT4.Gauge.MaxwellStatic
open Real Complex Set Filter
open scoped Topology
open AdS5CFT4.Gauge.ShearSpectral (black T bpos)
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency (exterior UP)
open AdS5CFT4.Gauge.TensorMomentum (clock clock_d df)
open AdS5CFT4.Gauge.CurrentHorizon (horizonRow)
def weight(longitudinal:Bool)(s:ℝ):ℝ:=if longitudinal then s else s⁻¹
def weightD(longitudinal:Bool)(s:ℝ):ℝ:=if longitudinal then 1 else -s⁻¹^2
theorem weight_pos(L:Bool){s:ℝ}(hs:0<s):0<weight L s:=by unfold weight;cases L <;>simp [hs,inv_pos.mpr hs]
theorem weight_jet(L:Bool){s:ℝ}(hs:0<s):HasDerivAt (weight L) (weightD L s) s:=by
  cases L
  · unfold weight weightD;simp only [Bool.false_eq_true,if_false]
    apply (hasDerivAt_inv hs.ne').congr_deriv
    ring
  · unfold weight weightD;simp only [if_true]
    exact hasDerivAt_id' s
theorem black_jet(s:ℝ):HasDerivAt black (df s) s:=by
  apply ((hasDerivAt_pow 4 s).const_sub 1).congr_deriv
  unfold df;norm_num <;>ring
def efRow(L:Bool)(q κ:ℂ)(s:ℝ)(A D DD:ℂ):ℂ:=
  if L then AdS5CFT4.Gauge.CurrentHorizon.Longitudinal.row q κ (1-(s:ℂ)) A (-D) DD
  else horizonRow q κ (1-(s:ℂ)) A (-D) DD
def staticRow(L:Bool)(q κ:ℂ)(s:ℝ)(A D DD:ℂ):ℂ:=
  (s*black s:ℝ)*DD+
  ((s*df s:ℝ)+(if L then (black s:ℂ) else -(black s:ℂ)))*D-
  (s:ℂ)*(q^2/(black s:ℂ)+κ)*A
theorem actual_clock_second(q:ℂ){s:ℝ}(hs:s∈exterior):
    HasDerivAt (fun t:ℝ=>q/(black t:ℂ)*clock q t)
        (clock q s*(q^2/(black s:ℂ)^2-q*(df s:ℂ)/(black s:ℂ)^2)) s:=by
  have nz:(black s:ℂ)≠0:=ofReal_ne_zero.mpr (bpos ⟨hs.1.le,hs.2⟩).ne'
  have J:HasDerivAt (fun t:ℝ=>q/(black t:ℂ)) (-q*(df s:ℂ)/(black s:ℂ)^2) s:=by
    apply ((hasDerivAt_const s q).div (black_jet s).ofReal_comp nz).congr_deriv
    ring
  apply (J.fun_mul (clock_d q hs)).congr_deriv;ring
theorem actual_clock_intertwiner (L:Bool)(q κ:ℂ){s:ℝ}(hs:s∈exterior)(A D DD:ℂ):
    efRow L q κ s (clock q s*A) (clock q s*(D+q/(black s:ℂ)*A))
        (clock q s*(DD+2*q/(black s:ℂ)*D+
           (q^2/(black s:ℂ)^2-q*(df s:ℂ)/(black s:ℂ)^2)*A))=
      clock q s*staticRow L q κ s A D DD:=by
  have nz:(black s:ℂ)≠0:=ofReal_ne_zero.mpr (bpos ⟨hs.1.le,hs.2⟩).ne'
  cases L <;>
    unfold efRow staticRow AdS5CFT4.Gauge.CurrentHorizon.Longitudinal.row
      AdS5CFT4.Gauge.CurrentHorizon.Longitudinal.Q AdS5CFT4.Gauge.CurrentHorizon.Longitudinal.R
      horizonRow AdS5CFT4.Gauge.CurrentHorizon.P AdS5CFT4.Gauge.CurrentHorizon.Q
      AdS5CFT4.Gauge.CurrentHorizon.R
  all_goals
    simp only [Bool.false_eq_true,if_false,if_true,sub_sub_cancel]
    push_cast
    field_simp [nz]
    unfold black df;push_cast
    ring

def canonFlux(L:Bool)(s:ℝ)(D:ℂ):ℂ:=(weight L s*black s:ℝ)*D
def qWeight(L:Bool)(s:ℝ):ℝ:=weight L s/black s
def kWeight(L:Bool)(s:ℝ):ℝ:=weight L s
def aWeight(L:Bool)(s:ℝ):ℝ:=1/(weight L s*black s)
def canonicalRow(L:Bool)(q:ℂ)(k s:ℝ)(W:UP):UP:=
    ((aWeight L s:ℂ)*W.2,((qWeight L s:ℂ)*q^2+(kWeight L s:ℂ)*(k:ℂ)^2)*W.1)
theorem actual_static_canonical(L:Bool)(q:ℂ)(k:ℝ){s:ℝ}(hs:s∈exterior){A D DD:ℂ}
    (E:staticRow L q ((k:ℂ)^2) s A D DD=0):
    canonicalRow L q k s (A,canonFlux L s D)=
      (D,((weightD L s*black s+weight L s*df s:ℝ):ℂ)*D+canonFlux L s DD):=by
  have F:0<black s:=bpos ⟨hs.1.le,hs.2⟩
  have W:0<weight L s:=weight_pos L hs.1
  apply Prod.ext
  · unfold canonicalRow aWeight canonFlux
    push_cast
    field_simp [ofReal_ne_zero.mpr F.ne',ofReal_ne_zero.mpr W.ne']
  · unfold canonicalRow qWeight kWeight canonFlux
    cases L
    all_goals
      unfold weight weightD staticRow at *
      simp only [Bool.false_eq_true,if_false,if_true] at *
      push_cast at *
      field_simp [ofReal_ne_zero.mpr F.ne',ofReal_ne_zero.mpr hs.1.ne'] at *
      all_goals first | linear_combination -E | linear_combination -(s:ℂ)*E | linear_combination -(s:ℂ)^2*E
theorem actual_flux_jet(L:Bool){s:ℝ}(hs:0<s){D:ℝ→ℂ}{DD:ℂ}(J:HasDerivAt D DD s):
    HasDerivAt (fun t=>canonFlux L t (D t))
      (((weightD L s*black s+weight L s*df s:ℝ):ℂ)*D s+canonFlux L s DD) s:=by
  have K:=((weight_jet L hs).fun_mul (black_jet s)).ofReal_comp
  exact K.fun_mul J
/-- Gauge-invariant longitudinal electric source in the actual
charge variable S=s(qY−fY_s) is minus the static radial momentum
times the true EF clock. This establishes the boundary condition
without incorrectly setting the charge datum itself to zero. -/
theorem longitudinal_source(q:ℂ)(s:ℝ)(h:0<black s)(A D:ℂ):
    (s:ℂ)*(q*(clock q s*A)-(black s:ℂ)*(clock q s*(D+q/(black s:ℂ)*A)))=
       -clock q s*canonFlux true s D:=by
  unfold canonFlux weight
  simp only [if_true]
  push_cast
  field_simp [ofReal_ne_zero.mpr h.ne'] <;>ring
#print axioms actual_clock_second
#print axioms actual_clock_intertwiner
#print axioms actual_static_canonical
#print axioms longitudinal_source
end AdS5CFT4.Gauge.MaxwellStatic
