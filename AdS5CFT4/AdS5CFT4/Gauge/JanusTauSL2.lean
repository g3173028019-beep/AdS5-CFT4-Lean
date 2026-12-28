import AdS5CFT4.Gauge.JanusTauGeodesic
/-! Actual determinant-one real Möbius transform relating the
vertical upper-half-plane geodesic i e^s to the nonlinear semicircle
axion-dilaton solution. Classical SL(2,R) orbit only: for quantum IIB
the exact modular group is SL(2,Z), not inferred here.
-/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTau
open Real
def gA(h R:ℝ):ℝ:=(h+R)/sqrt (2*R)
def gB(h R:ℝ):ℝ:=(h-R)/sqrt (2*R)
def gC(R:ℝ):ℝ:=1/sqrt (2*R)
theorem determinant_one(h:ℝ){R:ℝ}(hR:0<R):gA h R*gC R-gB h R*gC R=1:=by
  unfold gA gB gC
  have q:0<sqrt (2*R):=sqrt_pos.2 (by positivity)
  field_simp [q.ne']
  rw [sq_sqrt (by positivity:0≤R*2)];ring

def verticalPoint(s:ℝ):ℂ:=Complex.I*Complex.ofReal (Real.exp s)
def semiPoint(h R s:ℝ):ℂ:=Complex.ofReal (axion h R s)+Complex.I*Complex.ofReal (R/Real.cosh s)
def sl2Action(h R s:ℝ):ℂ:=
  ((gA h R:ℝ)*verticalPoint s+(gB h R:ℝ))/
    ((gC R:ℝ)*verticalPoint s+(gC R:ℝ))
theorem raw_mobius(h R s:ℝ):
    ((h+R:ℝ)*verticalPoint s+(h-R:ℝ))/(verticalPoint s+1)=semiPoint h R s:=by
  have N:verticalPoint s+1≠0:=by
    intro E;have f:=congrArg Complex.re E;simp [verticalPoint] at f
  apply (div_eq_iff N).mpr
  unfold verticalPoint semiPoint
  apply Complex.ext
  · simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
    unfold axion
    have E:=cosh_add_sinh s
    field_simp [(cosh_pos s).ne']
    linear_combination -R*E
  · simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
    unfold axion
    have E:exp s*(cosh s-sinh s)=1:=by rw [cosh_sub_sinh,←exp_add,add_neg_cancel,exp_zero]
    field_simp [(cosh_pos s).ne']
    linear_combination R*E
theorem actual_sl2_orbit(h:ℝ){R:ℝ}(hR:0<R)(s:ℝ):
    sl2Action h R s=semiPoint h R s:=by
  unfold sl2Action gA gB gC
  have Q:(sqrt (2*R):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sqrt_pos.2 (by positivity)).ne'
  rw [←raw_mobius h R s]
  push_cast
  rw [show ((h:ℂ)+R)/(sqrt (2*R):ℝ)*verticalPoint s+((h:ℂ)-R)/(sqrt (2*R):ℝ)=
       (((h:ℂ)+R)*verticalPoint s+(h-R))/(sqrt (2*R):ℝ) by ring,
      show 1/(sqrt (2*R):ℝ)*verticalPoint s+1/(sqrt (2*R):ℝ)=
       (verticalPoint s+1)/(sqrt (2*R):ℝ) by ring]
  rw [div_div_div_cancel_right₀ Q]
#print axioms determinant_one
#print axioms actual_sl2_orbit
end AdS5CFT4.Gauge.JanusTau
