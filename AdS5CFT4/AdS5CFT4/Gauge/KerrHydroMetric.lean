import AdS5CFT4.Moduli.EqualSpinKerrLapse
/-! Exact equal-spin neutral Kerr-AdS5 boundary-frame metric (unit
AdS radius). Original cohomogeneity-one Einstein solution is the
input, as in Dias–Horowitz–Santos 1105.4167 eqs. (2.18–21).
The complete mass-dependent induced tangential metric collapses to
a rank-one update in the nonrotating Einstein frame. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrHydro
open Real Finset
open AdS5CFT4.Moduli.EqualSpin
open scoped BigOperators
def a(m b:ℝ):ℝ:=m*(1-b^2)
def c(m b:ℝ):ℝ:=m*b^2
def lapseY(m b y:ℝ):ℝ:=1+y^2-a m b*y^4+c m b*y^6
def radY(m b y:ℝ):ℝ:=lapseY m b y/y^2
def squash(m b y:ℝ):ℝ:=1+c m b*y^4
def drag(m b y:ℝ):ℝ:=m*b*y^4/squash m b y
abbrev Tangent:=Fin 4→ℝ
def background(v w:Tangent):ℝ:= -v 0*w 0+v 1*w 1+v 2*w 2+v 3*w 3
def oneform(b:ℝ)(v:Tangent):ℝ:=v 0-b*v 1
def compactInduced(m b y:ℝ)(v w:Tangent):ℝ:=
  -lapseY m b y/squash m b y*v 0*w 0+
    squash m b y*(v 1-drag m b y*v 0)*(w 1-drag m b y*w 0)+v 2*w 2+v 3*w 3
theorem actual_rank_one {m b y:ℝ}(h:0<squash m b y)(v w:Tangent):
    compactInduced m b y v w=background v w-y^2*v 0*w 0+
      m*y^4*oneform b v*oneform b w:=by
  unfold compactInduced drag background oneform
  field_simp [h.ne']
  unfold lapseY squash a c
  ring
theorem actual_old_lapse {u w y:ℝ}(hy:0<y):
    lapse u w (1/y^2)=radY (mass u w) (spin u w) y:=by
  unfold lapse radY lapseY a c fiberC
  field_simp [hy.ne'] <;>ring
theorem actual_old_squash {u w y:ℝ}(hy:0<y):
    squashing u w (1/y^2)=squash (mass u w) (spin u w) y:=by
  unfold squashing squash fiberC c
  field_simp [hy.ne'] <;>ring
theorem actual_old_drag {u w y:ℝ}(hy:0<y):
    dragging u w (1/y^2)=drag (mass u w) (spin u w) y:=by
  unfold dragging drag squash fiberC c
  have E: (1/y^2)^2+mass u w*spin u w^2=(1+mass u w*spin u w^2*y^4)/y^4:=by
    field_simp [hy.ne'] <;>ring
  rw [E,div_div_eq_mul_div]
theorem positive_squash {m b:ℝ}(hm:0≤m)(y:ℝ):0<squash m b y:=by
  unfold squash c
  positivity
/-- Original induced cohomogeneity-one metric in the actual round
frame: time and Hopf direction coupled by dragging. The source
frame is nonrotating at the boundary. -/
def induced(u w x:ℝ)(v k:Tangent):ℝ:=
  -lapse u w x/squashing u w x*v 0*k 0+
    x*squashing u w x*(v 1-dragging u w x*v 0)*(k 1-dragging u w x*k 0)+x*(v 2*k 2+v 3*k 3)
theorem actual_induced_pullback {u w y:ℝ}(hy:0<y)(v k:Tangent):
    y^2*induced u w (1/y^2) v k=compactInduced (mass u w) (spin u w) y v k:=by
  unfold induced compactInduced
  rw [actual_old_lapse hy,actual_old_squash hy,actual_old_drag hy]
  unfold radY
  field_simp [hy.ne']
  <;>ring
def xAt(y:ℝ):ℝ:=1/y^2
theorem original_radial_jet {y:ℝ}(hy:0<y):HasDerivAt xAt (-2/y^3) y:=by
  convert (hasDerivAt_const y (1:ℝ)).div (hasDerivAt_pow 2 y) (pow_ne_zero _ hy.ne') using 1
  · rfl
  · norm_num;field_simp [hy.ne'] <;> ring
theorem actual_radial {u w y:ℝ}(hy:0<y):
    ((-2/y^3)^2)/(4*xAt y*lapse u w (xAt y))=
      1/(y^2*lapseY (mass u w) (spin u w) y):=by
  unfold xAt
  rw [actual_old_lapse hy]
  unfold radY
  by_cases E:lapseY (mass u w) (spin u w) y=0
  · simp [E]
  · field_simp [hy.ne',E] <;>ring
#print axioms actual_rank_one
#print axioms actual_old_lapse
#print axioms actual_old_drag
end AdS5CFT4.Gauge.KerrHydro
