import AdS5CFT4.Gauge.KIChargedScalarImproved
/-! Polynomial numerator of a further horizon-regular S-deformation.
Let x=u², Q=2−A x² and D=(1+m)Q. For 0≤A<2,
the added logarithmic derivative is m A² u³/D, coming
from Q^(-m A/(4(1+m))). No new decoupling ansatz is used.
The positivity proof is separate exact polynomial algebra. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged.Full
open KICharged Real Set
def den (A m x:ℝ):ℝ := (1+m)*(2-A*x^2)
def poly (A d m x:ℝ):ℝ :=
  let B := 1-(1+A)*x^2+A*x^3
  let H := m+6*d*x
  let P := 4+m*x
  let D := den A m x
  let C := m^2+m*x*(12+12*A-2*d-16*A*x)+d*(16+24*(1+A)*x^2-48*A*x^3)
  C*D^2-A^2*((-4*(1+A)+6*A*x)*x^2*D*H*P+
    B*(4*D*H*P+4*A*(1+m)*x^2*H*P+m*A^2*x^2*H*P-24*d*x*D*P+4*m*x*D*H))
def reduced (A m t x:ℝ):ℝ := poly A (1+A+m*t) m x
theorem exact_reduction (P:Parameters)(x:ℝ):
    poly (A P) P.d P.m x = reduced (A P) P.m P.t x := by
  have E:P.d=1+A P+P.m*P.t:=by unfold A;linarith only [P.physical]
  rw [reduced, ←E]
theorem denominator_pos {A m x:ℝ}(hA:A<2)(hn:0≤A)(hm:0<m)(hx:0≤x)(hx1:x<1):
    0<den A m x:=by
  unfold den
  apply mul_pos (by positivity)
  have E: x^2≤1:=(pow_lt_one₀ hx hx1 (by norm_num)).le
  nlinarith only [mul_nonneg hn (sub_nonneg.mpr E), hA]
#print axioms exact_reduction
#print axioms denominator_pos
end AdS5CFT4.Gauge.KICharged.Full
