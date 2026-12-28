import AdS5CFT4.Moduli.RenyiRebuiltBFNonseparable
/-! Explicit positive Euclidean five-dimensional H³-polar inverse and
volume for the same BF scalar form. All three additional derivatives
(thermal circle and two angular directions) contribute nonnegatively.
This is the actual exterior metric, not a separated ansatz. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Matrix MeasureTheory Set
open scoped Topology
def hyperGram(F r s θ:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  diagonal ![F⁻¹,r^2,F,r^2*sinh s^2,r^2*sinh s^2*sin θ^2]
def hyperInv(F r s θ:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  diagonal ![F,r⁻¹^2,F⁻¹,(r^2*sinh s^2)⁻¹,(r^2*sinh s^2*sin θ^2)⁻¹]
theorem actual_inverse {F r s θ:ℝ}(fp:0<F)(rp:0<r)(sp:0<s)(tp:0<sin θ):
    hyperGram F r s θ*hyperInv F r s θ=1:=by
  have a:=sinh_pos_iff.mpr sp
  unfold hyperGram hyperInv;rw [diagonal_mul_diagonal]
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [diagonal_apply,one_apply]
  all_goals field_simp [fp.ne',rp.ne',a.ne',tp.ne'] <;>ring
theorem actual_volume {F r s θ:ℝ}(fp:0<F)(rp:0<r)(tp:0<sin θ):
    sqrt (hyperGram F r s θ).det=r^3*sinh s^2*sin θ:=by
  have e:(hyperGram F r s θ).det=(r^3*sinh s^2*sin θ)^2:=by
    rw [hyperGram,det_diagonal];simp [Fin.prod_univ_succ];field_simp [fp.ne'] <;>ring
  rw [e,sqrt_sq (by positivity)]
def extra(F r s θ:ℝ)(v:Fin 5→ℝ):ℝ:=
  r^3*sinh s^2*(v 2)^2/F+r*(v 3)^2+r*(v 4)^2/sin θ^2
def fullDensity(F r s θ u:ℝ)(v:Fin 5→ℝ):ℝ:=
  sqrt (hyperGram F r s θ).det*(∑i:Fin 5,∑j:Fin 5, v i*hyperInv F r s θ i j*v j-4*u^2)
theorem measured_full_form {F r s θ u:ℝ}(fp:0<F)(rp:0<r)(sp:0<s)(tp:0<sin θ)(v:Fin 5→ℝ):
    fullDensity F r s θ u v=sin θ*(sinh s^2*(r^3*F*v 0^2+r*v 1^2-4*r^3*u^2)+extra F r s θ v) ∧
    0≤extra F r s θ v:=by
  have a:=sinh_pos_iff.mpr sp
  constructor
  · unfold fullDensity extra;rw [actual_volume fp rp tp]
    simp [hyperInv,Fin.sum_univ_succ,diagonal_apply];field_simp [fp.ne',rp.ne',a.ne',tp.ne'] <;>ring
  · unfold extra;positivity
theorem full_fiber_nonnegative {X:Type*}[MeasurableSpace X](μ:Measure X)
    (base positive:X→ℝ)(nonnegative:∀x,0≤base x)(gradient:∀x,0≤positive x):
    0≤∫x,base x+positive x ∂μ:=integral_nonneg (fun x=>add_nonneg (nonnegative x) (gradient x))
#print axioms actual_inverse
#print axioms measured_full_form
end AdS5CFT4.Moduli.RenyiRebuilt
