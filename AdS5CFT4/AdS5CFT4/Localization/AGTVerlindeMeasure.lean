import AdS5CFT4.Localization.AGTVerlindeWave
/-! Independent actual arbitrary-real weight holomorphic shift
integral of the physical SU(2) AGT wave. The full representation
has weights s = -j,...,j with j half integral; screening
multiplicities of this irreducible Verlinde prescription are
distinct from those of a fused product of minimal lines. -/
noncomputable section
open Complex MeasureTheory Finset
namespace AdS5CFT4.Localization.AGT

def magneticRate(x y s:ℝ):ℝ:=Real.pi*s^2*(x^2+y^2)/y
def electricRate(y s:ℝ):ℝ:=Real.pi*s^2/y
def electricOverlap(y s:ℝ):ℂ:=
    ∫p:ℝ,(Real.exp (-(4*Real.pi*y)*p^2):ℂ)*((p:ℂ)^2*Complex.exp (-4*Real.pi*(s:ℂ)*(p:ℂ)))
def magneticWeight(x y s:ℝ):ℂ:=overlap x y s/overlap x y 0
def electricWeight(y s:ℝ):ℂ:=electricOverlap y s/electricOverlap y 0
lemma magnetic_exp{x y s:ℝ}(Y:0<y):
    constantSource x y s+(width y:ℂ)^2*(linSource x y s)^2/2=(magneticRate x y s:ℝ):=by
  rw [←Complex.ofReal_pow,width_sq Y]
  unfold constantSource linSource magneticRate tau
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Y.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring_nf
  rw [I_sq]
  ring
lemma magnetic_poly{x y s:ℝ}(Y:0<y):
    (width y:ℂ)^2+(width y:ℂ)^4*(linSource x y s)^2+
      I*(s:ℂ)*(width y:ℂ)^2*linSource x y s=
        (width y:ℂ)^2*(1+2*(magneticRate x y s:ℂ)):=by
  rw [show (width y:ℂ)^4=((width y:ℂ)^2)^2 by ring,←Complex.ofReal_pow,width_sq Y]
  unfold linSource magneticRate tau
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Y.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring_nf
  rw [I_sq]
  ring
theorem overlap_value{x y s:ℝ}(Y:0<y):
    overlap x y s=(Real.sqrt (2*Real.pi*(MagneticCircle.v y:ℝ)):ℂ)*(width y:ℂ)^2*
      (Complex.exp (magneticRate x y s:ℂ)*(1+2*(magneticRate x y s:ℂ))):=by
  rw [actual_overlap Y,actual_shift_moment,magnetic_poly Y,←magnetic_exp Y,Complex.exp_add]
  ring
lemma norm_factor_ne_zero{y:ℝ}(Y:0<y):
    (Real.sqrt (2*Real.pi*(MagneticCircle.v y:ℝ)):ℂ)*(width y:ℂ)^2≠0:=by
  have P:=variance_positive Y
  have W:0<width y:=Real.sqrt_pos.mpr P
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr W.ne')
theorem magnetic_exact{x y s:ℝ}(Y:0<y):
    magneticWeight x y s=Complex.exp (magneticRate x y s:ℂ)*(1+2*(magneticRate x y s:ℂ)):=by
  unfold magneticWeight
  rw [overlap_value Y,overlap_value Y,show magneticRate x y 0=0 by simp [magneticRate]]
  simp only [Complex.ofReal_zero,Complex.exp_zero,mul_zero,add_zero,mul_one]
  exact mul_div_cancel_left₀ _ (norm_factor_ne_zero Y)
theorem electric_value{y s:ℝ}(Y:0<y):
    electricOverlap y s=(Real.sqrt (2*Real.pi*(MagneticCircle.v y:ℝ)):ℂ)*(width y:ℂ)^2*
      (Complex.exp (electricRate y s:ℂ)*(1+2*(electricRate y s:ℂ))):=by
  unfold electricOverlap
  rw [real_contour_transport Y _ (by fun_prop)]
  have H: (∫u:ℝ,((width y*u:ℝ):ℂ)^2*Complex.exp (-4*Real.pi*(s:ℂ)*((width y*u:ℝ):ℂ)) ∂stdGaussian)
      =stdShift (width y) (-4*Real.pi*(s:ℂ)) 0:=by simp [stdShift,Complex.ofReal_mul]
  rw [H,actual_shift_moment]
  have E:(width y:ℂ)^2*(-4*(Real.pi:ℂ)*(s:ℂ))^2/2=(electricRate y s:ℂ):=by
    rw [←Complex.ofReal_pow,width_sq Y]
    unfold electricRate
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Y.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  have P:(width y:ℂ)^2+(width y:ℂ)^4*(-4*(Real.pi:ℂ)*(s:ℂ))^2=(width y:ℂ)^2*(1+2*(electricRate y s:ℂ)):=by
    rw [←E]
    ring
  simp only [zero_mul,zero_add,add_zero]
  rw [E,P]
  ring
theorem electric_exact{y s:ℝ}(Y:0<y):
    electricWeight y s=Complex.exp (electricRate y s:ℂ)*(1+2*(electricRate y s:ℂ)):=by
  unfold electricWeight
  rw [electric_value Y,electric_value Y,show electricRate y 0=0 by simp [electricRate]]
  simp only [Complex.ofReal_zero,Complex.exp_zero,mul_zero,add_zero,mul_one]
  exact mul_div_cancel_left₀ _ (norm_factor_ne_zero Y)

def spinWeight(j:ℕ)(i:Fin (j+1)):ℝ:=(i:ℕ)-(j:ℝ)/2
def magneticSpin(j:ℕ)(x y:ℝ):ℂ:=∑i:Fin (j+1),magneticWeight x y (spinWeight j i)
def electricSpin(j:ℕ)(y:ℝ):ℂ:=∑i:Fin (j+1),electricWeight y (spinWeight j i)
theorem all_spin_S(j:ℕ){x y:ℝ}(Y:0<y):
    magneticSpin j x y=electricSpin j (y/(x^2+y^2)):=by
  unfold magneticSpin electricSpin
  apply sum_congr rfl
  intro i _
  have Q:0<x^2+y^2:=by positivity
  rw [magnetic_exact Y,electric_exact (div_pos Y Q)]
  have R:magneticRate x y (spinWeight j i)=electricRate (y/(x^2+y^2)) (spinWeight j i):=by
    unfold magneticRate electricRate
    rw [div_div_eq_mul_div]
  rw [R]
#print axioms magnetic_exact
#print axioms electric_exact
#print axioms all_spin_S
end AdS5CFT4.Localization.AGT
