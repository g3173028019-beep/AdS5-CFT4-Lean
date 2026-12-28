import AdS5CFT4.Moduli.D3ThermalProbeHamiltonian
/-! Exact first-integral radial curve for a D3 released from rest outside
the black brane. The squared DBI discriminant is affine in r⁴ because
the electric C4 and metric warp factors are correlated. This yields an
explicit proper-time fall, rather than a generic numerical trajectory. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalProbe
open Real Filter Set
open scoped Topology

def releaseE(T L H R0:ℝ):ℝ:=staticFree T L H R0
def gapSlope(T L H R0:ℝ):ℝ:=T/L^4*(2*cost T L H-2*releaseE T L H R0)
def radialDisc(T L H R0 R:ℝ):ℝ:= (releaseE T L H R0+potentialOffset T L H R)^2-restFactor T L H R^2

theorem rest_square {T L H R:ℝ}(lp:0<L)(hp:0<H)(hr:H≤R):
    restFactor T L H R^2=potentialOffset T L H R^2+2*cost T L H*potentialOffset T L H R:=by
  have rp:=hp.trans_le hr
  unfold restFactor potentialOffset cost C4
  rw [mul_pow,w_sq hp hr]
  unfold blackFactor
  field_simp [lp.ne',rp.ne'];ring

theorem gapSlope_pos {T L H R0:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0):0<gapSlope T L H R0:=by
  have h:0<2*cost T L H-2*releaseE T L H R0:=by
    unfold releaseE
    linarith [(free_between lp hp tp rr).2]
  unfold gapSlope
  positivity

theorem exact_discriminant {T L H R0 R:ℝ}(lp:0<L)(hp:0<H)(rr:H<R0)(hr:H≤R):
    radialDisc T L H R0 R=gapSlope T L H R0*(R0^4-R^4):=by
  have e:releaseE T L H R0+potentialOffset T L H R0=restFactor T L H R0:=by
    unfold releaseE
    rw [←rest_energy lp hp rr T]
    ring
  have zeroD:radialDisc T L H R0 R0=0:=by rw [radialDisc,e,sub_self]
  rw [radialDisc,rest_square lp hp hr] 
  rw [radialDisc,rest_square lp hp rr.le] at zeroD
  unfold potentialOffset C4 at zeroD
  unfold potentialOffset C4 gapSlope
  linear_combination zeroD

theorem discriminant_pos {T L H R0 R:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(hr:H<R)(rr:R<R0):
    0<radialDisc T L H R0 R:=by
  rw [exact_discriminant lp hp (hr.trans rr) hr.le]
  exact mul_pos (gapSlope_pos tp lp hp (hr.trans rr)) (sub_pos.mpr (pow_lt_pow_left₀ rr (hp.trans hr).le (by decide)))

theorem offset_nonneg {T L H R:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(hr:H≤R):0≤potentialOffset T L H R:=by
  have h:0≤R^4-H^4:=sub_nonneg.mpr (pow_le_pow_left₀ hp.le hr 4)
  unfold potentialOffset C4
  positivity

def infallV(T L H R0 R:ℝ):ℝ:= -Black.lapse L H R*sqrt (radialDisc T L H R0 R)/(releaseE T L H R0+potentialOffset T L H R)

theorem actual_energy_branch {T L H R0 R:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(hr:H<R)(rr:R<R0):
    |infallV T L H R0 R|<Black.lapse L H R∧infallV T L H R0 R<0∧
    speedFactor L H R (infallV T L H R0 R)=restFactor T L H R/(releaseE T L H R0+potentialOffset T L H R)∧
    energy T L H R (infallV T L H R0 R)=releaseE T L H R0:=by
  let A:=restFactor T L H R
  let P:=releaseE T L H R0+potentialOffset T L H R
  let D:=radialDisc T L H R0 R
  let f:=Black.lapse L H R
  have ap:0<A:=rest_pos tp lp hp hr
  have ep:0<releaseE T L H R0:=(free_between lp hp tp (hr.trans rr)).1
  have pp:0<P:=add_pos_of_pos_of_nonneg ep (offset_nonneg tp lp hp hr.le)
  have dp:0<D:=discriminant_pos tp lp hp hr rr
  have fp:0<f:=exterior_lapse_pos lp hp hr
  have de:D=P^2-A^2:=rfl
  have ds:(sqrt D)^2=D:=sq_sqrt dp.le
  have dt:sqrt D<P:=by nlinarith [sqrt_nonneg D]
  have ev:infallV T L H R0 R= -f*sqrt D/P:=rfl
  have vt:|infallV T L H R0 R|<f:=by
    rw [ev,abs_div,abs_mul,abs_neg,abs_of_pos fp,abs_of_nonneg (sqrt_nonneg D),abs_of_pos pp]
    exact (div_lt_iff₀ pp).mpr (by nlinarith)
  have neg:infallV T L H R0 R<0:=by rw [ev];exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos fp) (sqrt_pos.mpr dp)) pp
  have q:speedFactor L H R (infallV T L H R0 R)=A/P:=by
    unfold speedFactor
    change sqrt (1-(infallV T L H R0 R/f)^2)=A/P
    rw [ev]
    rw [show -f*sqrt D/P/f= -sqrt D/P by field_simp [pp.ne',fp.ne'] <;>ring]
    have h:1-(-sqrt D/P)^2=(A/P)^2:=by
      field_simp [pp.ne']
      nlinarith
    rw [h,sqrt_sq (div_nonneg ap.le pp.le)]
  refine ⟨vt,neg,q,?_⟩
  rw [true_energy lp hp hr vt T,q]
  change A/(A/P)-potentialOffset T L H R=releaseE T L H R0
  rw [div_div_eq_mul_div]
  field_simp [ap.ne',pp.ne']
  dsimp [P]
  ring
#print axioms exact_discriminant
#print axioms actual_energy_branch
end AdS5CFT4.Moduli.ThermalProbe
