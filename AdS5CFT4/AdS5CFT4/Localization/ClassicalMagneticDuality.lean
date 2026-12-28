import AdS5CFT4.Localization.ClassicalMagneticPhysical
/-! In Cartan eigenvalue coordinates with long-root length squared 2,
the primal metric is c_G I, c_B=c_D=1, c_C=2. The dual metric is
c_L I, c_G c_L=n_G, and electric characters use the dual weight
coordinates. With the real magnetic classical action and pole shifts
from the independent massless localization formula, this derives
the exact finite-rank Hecke S relation τ'=-1/(n_G τ).
Only physical minuscule orbits without additional screening are
identified with the full magnetic operator. -/
open Real Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.ClassicalMagnetic

def metric:Family→ℝ
  | .B | .D =>1
  | .C =>2
def lacing:Family→ℝ
  | .B | .C =>2
  | .D =>1
lemma metric_pos(f:Family):0<metric f:=by cases f <;>norm_num [metric]
lemma lacing_pos(f:Family):0<lacing f:=by cases f <;>norm_num [lacing]
theorem metric_dual(f:Family):metric f*metric (dual f)=lacing f:=by
  cases f <;>norm_num [metric,dual,lacing]
-- Cartan dual length squared of e_i ± e_j and the respective axial root.
def pairLength(f:Family):ℝ:=2/metric f
def axialLength(f:Family):ℝ:=
  match f with
  | .B =>1/metric f
  | .C =>4/metric f
  | .D =>0
theorem B_lengths:pairLength .B=2 ∧ axialLength .B=1:=by norm_num [pairLength,axialLength,metric]
theorem C_lengths:pairLength .C=1 ∧ axialLength .C=2:=by norm_num [pairLength,axialLength,metric]
theorem D_lengths:pairLength .D=2:=by norm_num [pairLength,metric]

def phase(f:Family)(χ y:ℝ):ℂ:=
  (sqrt (π*metric f/y):ℂ)*(-(χ:ℂ)+(y:ℂ)*Complex.I)
def dualY(f:Family)(χ y:ℝ):ℝ:=y/(lacing f*(χ^2+y^2))
def strength(f:Family)(y:ℝ):ℝ:=sqrt (π/(metric f*y))
theorem phase_sq(f:Family)(χ:ℝ){y:ℝ}(Y:0<y):
    ‖phase f χ y‖^2=π*metric f*(χ^2+y^2)/y:=by
  rw [←Complex.normSq_eq_norm_sq]
  unfold phase
  rw [map_mul,Complex.normSq_ofReal,←sq,sq_sqrt (div_pos (mul_pos pi_pos (metric_pos f)) Y).le]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring
lemma Y_positive(f:Family)(χ:ℝ){y:ℝ}(Y:0<y):0<dualY f χ y:=by
  unfold dualY
  exact div_pos Y (mul_pos (lacing_pos f) (by positivity))
theorem S_strength(f:Family)(χ:ℝ){y:ℝ}(Y:0<y):
    strength (dual f) (dualY f χ y)=‖phase f χ y‖:=by
  unfold strength
  have H:π/(metric (dual f)*dualY f χ y)=‖phase f χ y‖^2:=by
    rw [phase_sq f χ Y,dualY,←metric_dual f]
    field_simp [(metric_pos f).ne',(metric_pos (dual f)).ne',Y.ne',
      show χ^2+y^2≠0 from (by positivity : 0<χ^2+y^2).ne']
  rw [H,sqrt_sq (norm_nonneg _)]
theorem S_sector{N:ℕ}(f:Family)(B:cartan N)(χ:ℝ){y:ℝ}(Y:0<y):
    magnet f B (phase f χ y)=electric (dual f)
      (fun i↦strength (dual f) (dualY f χ y)*B i):=by
  rw [S_strength f χ Y,true_sector]
def magneticOrbit{N:ℕ}{ι:Type*}[Fintype ι](f:Family)(B:ι→cartan N)(χ y:ℝ):ℝ:=
  (∑p,magnet f (B p) (phase f χ y))/(Fintype.card ι:ℝ)
def electricOrbit{N:ℕ}{ι:Type*}[Fintype ι](f:Family)(B:ι→cartan N)(y:ℝ):ℝ:=
  (∑p,electric f (fun i↦strength f y*B p i))/(Fintype.card ι:ℝ)
theorem S_orbit{N:ℕ}{ι:Type*}[Fintype ι](f:Family)(B:ι→cartan N)(χ:ℝ){y:ℝ}(Y:0<y):
    magneticOrbit f B χ y=electricOrbit (dual f) B (dualY f χ y):=by
  unfold magneticOrbit electricOrbit
  simp_rw [S_sector f _ χ Y]
#print axioms phase_sq
#print axioms S_orbit
end AdS5CFT4.Localization.ClassicalMagnetic
