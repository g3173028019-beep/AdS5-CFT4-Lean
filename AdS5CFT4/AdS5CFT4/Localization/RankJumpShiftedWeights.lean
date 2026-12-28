import Mathlib
/-! Actual even/odd shifted-Nahm weight in Komatsu-Wang
arXiv:2004.09514 Eq.(3.50)-(3.51), with the complex roots kept
prior to regrouping. The localized matrix model is a physical
input. Pairing the literal imaginary Nahm roots provides the
exact polynomial and removes its overall phase. -/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.RankJumpShifted

def root(k i:ℕ):ℝ:=(i:ℝ)-((k:ℝ)-1)/2
def numerator(k:ℕ)(a:ℝ):ℂ:=∏i∈range k,((a:ℂ)-Complex.I*(root k i:ℂ))
def shiftedCosh(k:ℕ)(a:ℝ):ℂ:=Complex.cosh ((Real.pi*a:ℝ)+(Real.pi*(k:ℝ)/2:ℝ)*Complex.I)
def original(k:ℕ)(a:ℝ):ℂ:=numerator k a/(2*shiftedCosh k a)

def evenPoly(m:ℕ)(a:ℝ):ℝ:=∏i∈range m,(a^2+((i:ℝ)+1/2)^2)
def oddPoly(m:ℕ)(a:ℝ):ℝ:=∏i∈range m,(a^2+((i:ℝ)+1)^2)

theorem numerator_step(k:ℕ)(a:ℝ):numerator (k+2) a=
    numerator k a*((a:ℂ)^2+(((k:ℝ)+1)/2:ℝ)^2):=by
  unfold numerator
  rw [show k+2=k+1+1 by omega,prod_range_succ',prod_range_succ]
  have H:(∏i∈range k,((a:ℂ)-Complex.I*(root (k+1+1) (i+1):ℂ)))=
    ∏i∈range k,((a:ℂ)-Complex.I*(root k i:ℂ)):=by
    apply prod_congr rfl;intro i _
    have R:root (k+1+1) (i+1)=root k i:=by unfold root;push_cast;ring
    rw [R]
  rw [H]
  have A:root (k+1+1) (k+1)=((k:ℝ)+1)/2:=by unfold root;push_cast;ring
  have B:root (k+1+1) 0= -(((k:ℝ)+1)/2):=by unfold root;push_cast;ring
  rw [A,B,Complex.ofReal_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem numerator_even(m:ℕ)(a:ℝ):numerator (2*m) a=(evenPoly m a:ℂ):=by
  induction m with
  | zero=>simp [numerator,evenPoly]
  | succ m ih=>
    rw [show 2*(m+1)=2*m+2 by omega,numerator_step,ih]
    unfold evenPoly
    rw [prod_range_succ]
    push_cast
    ring

theorem numerator_odd(m:ℕ)(a:ℝ):numerator (2*m+1) a=(a:ℂ)*(oddPoly m a:ℂ):=by
  induction m with
  | zero=>simp [numerator,oddPoly,root]
  | succ m ih=>
    rw [show 2*(m+1)+1=2*m+1+2 by omega,numerator_step,ih]
    unfold oddPoly
    rw [prod_range_succ]
    push_cast
    ring

theorem shifted_even(m:ℕ)(a:ℝ):shiftedCosh (2*m) a=(-1:ℂ)^m*(Real.cosh (Real.pi*a):ℂ):=by
  unfold shiftedCosh
  have E:(Real.pi*((2*m:ℕ):ℝ)/2:ℝ)=(m:ℝ)*Real.pi:=by push_cast;ring
  rw [E,Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,
    ←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_nat_mul_pi,Real.sin_nat_mul_pi,
    ←Complex.ofReal_cosh]
  push_cast
  ring

theorem shifted_odd(m:ℕ)(a:ℝ):shiftedCosh (2*m+1) a=
    (-1:ℂ)^m*Complex.I*(Real.sinh (Real.pi*a):ℂ):=by
  unfold shiftedCosh
  have E:(Real.pi*((2*m+1:ℕ):ℝ)/2:ℝ)=(m:ℝ)*Real.pi+Real.pi/2:=by push_cast;ring
  rw [E,Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,
    ←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,
    Real.sin_nat_mul_pi,Real.cos_nat_mul_pi,←Complex.ofReal_sinh]
  push_cast
  ring

def regularOdd(a:ℝ):ℝ:=if a=0 then 1/(2*Real.pi) else a/(2*Real.sinh (Real.pi*a))
def evenWeight(m:ℕ)(a:ℝ):ℝ:=evenPoly m a/(2*Real.cosh (Real.pi*a))
def oddWeight(m:ℕ)(a:ℝ):ℝ:=oddPoly m a*regularOdd a

theorem phase_sq(m:ℕ):((-1:ℂ)^m)^2=1:=by
  rw [←pow_mul,mul_comm m 2,pow_mul];norm_num

theorem phase_inv(m:ℕ):((-1:ℂ)^m)⁻¹=(-1:ℂ)^m:=by
  have P:((-1:ℂ)^m)≠0:=pow_ne_zero _ (by norm_num)
  have H:((-1:ℂ)^m)*((-1:ℂ)^m)=1:=by simpa [pow_two] using phase_sq m
  calc
    _=((-1:ℂ)^m)⁻¹*(((-1:ℂ)^m)*((-1:ℂ)^m)):=by rw [H,mul_one]
    _=(((-1:ℂ)^m)⁻¹*((-1:ℂ)^m))*((-1:ℂ)^m):=by rw [mul_assoc]
    _=_:=by rw [inv_mul_cancel₀ P,one_mul]

theorem original_even(m:ℕ)(a:ℝ):
    original (2*m) a=(-1:ℂ)^m*(evenWeight m a:ℂ):=by
  rw [original,numerator_even,shifted_even]
  unfold evenWeight
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,phase_inv]
  ring

theorem original_odd(m:ℕ)(a:ℝ)(A:a≠0):
    original (2*m+1) a=(-1:ℂ)^m*(-Complex.I)*(oddWeight m a:ℂ):=by
  rw [original,numerator_odd,shifted_odd]
  unfold oddWeight regularOdd
  rw [if_neg A]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,phase_inv,Complex.inv_I]
  ring

#print axioms numerator_even
#print axioms numerator_odd
#print axioms original_even
#print axioms original_odd
end AdS5CFT4.Localization.RankJumpShifted
