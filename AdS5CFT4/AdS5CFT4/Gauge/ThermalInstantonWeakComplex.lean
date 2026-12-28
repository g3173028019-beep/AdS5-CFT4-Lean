import AdS5CFT4.Gauge.ThermalInstantonComplex
/-! Selected nonlinear original dilaton/continued-axion source
equations, not just the harmonic auxiliary field. The real
Euclidean source action is 2π n(e^−φ+a) minus i2π nχ∞.
Its scalar variations give shell charge n and −n e^−φ. The
same normal source fixes BOTH weak nonlinear equations.
Smearing is a fixed coordinate density (not varied with metric). -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalInstanton
open Real Filter MeasureTheory Set AdS5CFT4.Moduli.Black
open scoped Topology
def phiField(gs Q L H a r:ℝ):ℝ:=phi (field gs Q L H a r)
def aField(gs Q L H a r:ℝ):ℝ:=aVal gs (field gs Q L H a r)
def phiCurrent(gs Q L H a r:ℝ):ℝ:=P L H r*deriv (phiField gs Q L H a) r
def axionCurrent(gs Q L H a r:ℝ):ℝ:=P L H r*exp (2*phiField gs Q L H a r)*deriv (aField gs Q L H a) r
def axionSquare(gs Q L H a r:ℝ):ℝ:=P L H r*exp (2*phiField gs Q L H a r)*(deriv (aField gs Q L H a) r)^2
theorem nonlinear_currents {gs Q L H a r:ℝ}(hg:0<gs)(hQ:0≤Q)(hL:0<L)(hH:0<H)(ha:H<a)(hr:r≠a):
    phiCurrent gs Q L H a r=(P L H r*deriv (field gs Q L H a) r)/field gs Q L H a r ∧
    axionCurrent gs Q L H a r=P L H r*deriv (field gs Q L H a) r:=by
  have H0:=actual_positive hg hQ hL hH ha r
  have D:HasDerivAt (field gs Q L H a) (deriv (field gs Q L H a) r) r:=by
    rcases lt_or_gt_of_ne hr with h|h
    · have A:=inner_jet gs Q L H a h
      rw [A.deriv];exact A
    · have A:=outer_jet (gs:=gs) (Q:=Q) hL hH ha h
      rw [A.deriv];exact A
  have A:=scalar_jets D H0 gs
  constructor
  · rw [phiCurrent,show deriv (phiField gs Q L H a) r=deriv (field gs Q L H a) r/field gs Q L H a r from A.1.deriv]
    ring
  · rw [axionCurrent,show deriv (aField gs Q L H a) r=deriv (field gs Q L H a) r/(field gs Q L H a r)^2 from A.2.deriv]
    exact axion_flux_identity H0 _ _
theorem inner_currents {gs Q L H a r:ℝ}(hg:0<gs)(hQ:0≤Q)(hL:0<L)(hH:0<H)(ha:H<a)(hr:r<a):
    phiCurrent gs Q L H a r=0 ∧ axionCurrent gs Q L H a r=0 ∧ axionSquare gs Q L H a r=0:=by
  have C:=nonlinear_currents hg hQ hL hH ha hr.ne
  have F:=actual_flux_inner gs Q L H a hr
  have A:=scalar_jets (inner_jet gs Q L H a hr) (actual_positive hg hQ hL hH ha r) gs
  have D:deriv (aField gs Q L H a) r=0:=by
    change deriv (fun r=>aVal gs (field gs Q L H a r)) r=0
    rw [A.2.deriv]
    simp
  rw [C.1,C.2,F,axionSquare,D]
  simp
def exteriorH(gs Q L H r:ℝ):ℝ:=gs+Q*green L H r
theorem exteriorH_pos {gs Q L H r:ℝ}(hg:0<gs)(hQ:0≤Q)(hL:0<L)(hH:0<H)(hr:H<r):
    0<exteriorH gs Q L H r:=by
  have :=Green_positive hL hH hr
  unfold exteriorH
  positivity
theorem exteriorH_jet {gs Q L H r:ℝ}(hL:0<L)(hH:0<H)(hr:H<r):
    HasDerivAt (exteriorH gs Q L H) (-Q/P L H r) r:=by
  unfold exteriorH
  convert ((green_jet hL hH hr).const_mul Q).const_add gs using 1 <;>ring
theorem outer_currents {gs Q L H a r:ℝ}(hg:0<gs)(hQ:0≤Q)(hL:0<L)(hH:0<H)(ha:H<a)(hr:a<r):
    phiCurrent gs Q L H a r= -Q/exteriorH gs Q L H r ∧
    axionCurrent gs Q L H a r= -Q ∧
    axionSquare gs Q L H a r=Q^2/(P L H r*(exteriorH gs Q L H r)^2):=by
  have C:=nonlinear_currents hg hQ hL hH ha hr.ne'
  have F:=actual_flux_outer (gs:=gs) (Q:=Q) hL hH ha hr
  have hp:=actual_positive hg hQ hL hH ha r
  have A:=scalar_jets (outer_jet (gs:=gs) (Q:=Q) hL hH ha hr) hp gs
  have D:deriv (aField gs Q L H a) r=(-Q/P L H r)/(field gs Q L H a r)^2:=A.2.deriv
  have S:exp (2*phiField gs Q L H a r)=(field gs Q L H a r)^2:=by
    rw [phiField,phi,show 2*log (field gs Q L H a r)=log (field gs Q L H a r)+log (field gs Q L H a r) by ring,
      exp_add,exp_log hp];ring
  rw [C.1,C.2,F,axionSquare,D,S]
  have R:=P_pos hL hH (lt_trans ha hr)
  have E:field gs Q L H a r=exteriorH gs Q L H r:=(outer hr.le)
  rw [←E]
  refine ⟨rfl,rfl,?_⟩
  field_simp [R.ne',hp.ne']
theorem exterior_phi_current_jet {gs Q L H r:ℝ}(hg:0<gs)(hQ:0≤Q)(hL:0<L)(hH:0<H)(hr:H<r):
    HasDerivAt (fun r=> -Q/exteriorH gs Q L H r)
      (-Q^2/(P L H r*(exteriorH gs Q L H r)^2)) r:=by
  have E:=exteriorH_pos hg hQ hL hH hr
  have A:=(hasDerivAt_const r (-Q:ℝ)).div (exteriorH_jet hL hH hr) E.ne'
  convert A using 1 <;>simp <;>ring
theorem actual_dilaton_local_eom {gs Q L H a r:ℝ}(hg:0<gs)(hQ:0≤Q)(hL:0<L)(hH:0<H)(ha:H<a)(hr:a<r):
    deriv (phiCurrent gs Q L H a) r+axionSquare gs Q L H a r=0:=by
  have A:=exterior_phi_current_jet hg hQ hL hH (lt_trans ha hr)
  have B:HasDerivAt (phiCurrent gs Q L H a) (-Q^2/(P L H r*(exteriorH gs Q L H r)^2)) r:=by
    apply A.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with u hu
    exact (outer_currents hg hQ hL hH ha hu).1
  rw [B.deriv,(outer_currents hg hQ hL hH ha hr).2.2]
  ring
theorem actual_axion_local_eom {gs Q L H a r:ℝ}(hg:0<gs)(hQ:0≤Q)(hL:0<L)(hH:0<H)(ha:H<a)(hr:a<r):
    deriv (axionCurrent gs Q L H a) r=0:=by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const r (-Q:ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with u hu
  exact (outer_currents hg hQ hL hH ha hu).2.1
#print axioms nonlinear_currents
#print axioms actual_dilaton_local_eom
#print axioms actual_axion_local_eom
end AdS5CFT4.Gauge.ThermalInstanton
