import AdS5CFT4.Localization.RankJumpShiftedPositive
/-! The exact real parity-paired Nahm weight is one and the same
Euler gamma pair. No integer product at a removable zero is
interpreted as an undefined ratio, and no contour is shifted. -/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.RankJumpShifted

def gammaPair(h a:ℝ):ℂ:=
  Gamma ((h:ℂ)+(a:ℂ)*I)*Gamma ((h:ℂ)-(a:ℂ)*I)

theorem gamma_step(h a:ℝ)(H:0<h):
    gammaPair (h+1) a=((h^2+a^2:ℝ):ℂ)*gammaPair h a:=by
  unfold gammaPair
  have A:((h:ℂ)+(a:ℂ)*I)≠0:=by
    intro E;have J:=congrArg Complex.re E
    simp [Complex.add_re,Complex.mul_re] at J
    exact H.ne' J
  have B:((h:ℂ)-(a:ℂ)*I)≠0:=by
    intro E;have J:=congrArg Complex.re E
    simp [Complex.sub_re,Complex.mul_re] at J
    exact H.ne' J
  push_cast
  rw [show (h:ℂ)+1+(a:ℂ)*I=(h:ℂ)+(a:ℂ)*I+1 by ring,
    show (h:ℂ)+1-(a:ℂ)*I=(h:ℂ)-(a:ℂ)*I+1 by ring,
    Gamma_add_one _ A,Gamma_add_one _ B]
  have E:((h:ℂ)+(a:ℂ)*I)*((h:ℂ)-(a:ℂ)*I)=(h:ℂ)^2+(a:ℂ)^2:=by
    ring_nf
    simp [Complex.I_sq]
  calc
    _=(((h:ℂ)+(a:ℂ)*I)*((h:ℂ)-(a:ℂ)*I))*
      (Gamma ((h:ℂ)+(a:ℂ)*I)*Gamma ((h:ℂ)-(a:ℂ)*I)):=by ring
    _=_:=by rw [E]

theorem gamma_half(a:ℝ):
    gammaPair (1/2) a=2*(Real.pi:ℂ)*(evenWeight 0 a:ℂ):=by
  unfold gammaPair evenWeight evenPoly
  simp only [range_zero,prod_empty,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_cosh]
  have R:=Gamma_mul_Gamma_one_sub (1/2+(a:ℂ)*I)
  rw [show 1-(1/2+(a:ℂ)*I)=1/2-(a:ℂ)*I by ring,
    show (Real.pi:ℂ)*(1/2+(a:ℂ)*I)=Real.pi/2+((Real.pi*a:ℝ):ℂ)*I by push_cast;ring,
    sin_add,sin_pi_div_two,cos_pi_div_two,cos_mul_I,one_mul,zero_mul,add_zero] at R
  push_cast
  rw [R,ofReal_mul]
  ring

theorem gamma_one(a:ℝ):
    gammaPair 1 a=2*(Real.pi:ℂ)*(regularOdd a:ℂ):=by
  by_cases A:a=0
  · subst a
    simp [gammaPair,regularOdd,Gamma_one]
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  have B:((a:ℂ)*I)≠0:=mul_ne_zero (ofReal_ne_zero.mpr A) I_ne_zero
  have R:=Gamma_mul_Gamma_one_sub ((a:ℂ)*I)
  rw [show (Real.pi:ℂ)*((a:ℂ)*I)=((Real.pi*a:ℝ):ℂ)*I by push_cast;ring,
    sin_mul_I,←ofReal_sinh] at R
  have S:((Real.sinh (Real.pi*a):ℝ):ℂ)≠0:=
    ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero A))
  unfold gammaPair regularOdd
  rw [if_neg A]
  push_cast
  rw [show 1+(a:ℂ)*I=(a:ℂ)*I+1 by ring,Gamma_add_one _ B,mul_assoc,R]
  rw [show sinh ((Real.pi:ℂ)*(a:ℂ))=((Real.sinh (Real.pi*a):ℝ):ℂ) by rw [←ofReal_mul,ofReal_sinh]]
  field_simp [I_ne_zero,S]
  <;>ring

theorem gamma_even(m:ℕ)(a:ℝ):
    gammaPair ((m:ℝ)+1/2) a=2*(Real.pi:ℂ)*(evenWeight m a:ℂ):=by
  induction m with
  | zero=>simpa using gamma_half a
  | succ m IH=>
    rw [show ((m+1:ℕ):ℝ)+1/2=(m:ℝ)+1/2+1 by push_cast;ring,gamma_step _ _ (by positivity),IH]
    unfold evenWeight evenPoly
    rw [prod_range_succ]
    push_cast
    ring
theorem gamma_odd(m:ℕ)(a:ℝ):
    gammaPair ((m:ℝ)+1) a=2*(Real.pi:ℂ)*(oddWeight m a:ℂ):=by
  induction m with
  | zero=>simpa [oddWeight,oddPoly] using gamma_one a
  | succ m IH=>
    rw [show ((m+1:ℕ):ℝ)+1=(m:ℝ)+1+1 by push_cast;ring,gamma_step _ _ (by positivity),IH]
    unfold oddWeight oddPoly
    rw [prod_range_succ]
    push_cast
    ring

#print axioms gamma_even
#print axioms gamma_odd
end AdS5CFT4.Localization.RankJumpShifted
