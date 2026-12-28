import AdS5CFT4.Perturbative.QSCSmallSpinMu13Shift

/-! Literal five twist-two first-small-spin P-mu discontinuities,
1402.0871v3 §4.2 Eq.(4.5). Separate true Laurent tails from
polynomials and i-periodic sinh, for a convergent shift inversion.
No all-spin or finite-integer-spin gluing is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex
open AdS5CFT4.Perturbative.QSC (Mu matrix pf)
set_option backward.isDefEq.respectTransparency false

def speriod(u:ℂ):ℂ:=Complex.sinh ((2*Real.pi:ℝ)*u)

theorem speriod_shift(u:ℂ):speriod (u+I)=speriod u:=congrArg Mu.d (spinMu_period u)

theorem tail_regular_shift(c:ℝ)(j:ℕ)(w:ℂ)(C:0<c):
    tailRegular c j w=Icoeff c (2*j+1)+w^2*tailRegular c (j+1) w:=by
  unfold tailRegular
  rw [(tailRegular_abs c j w C).of_norm.tsum_eq_zero_add,←tsum_mul_left]
  simp only [Nat.zero_add,Nat.mul_zero,pow_zero,mul_one]
  congr 1
  apply tsum_congr
  intro n
  rw [show 2*(n+1+j)+1=2*(n+(j+1))+1 by omega,
    show 2*(n+1)=2+2*n by omega,pow_add]
  ring

def besselA(c:ℝ):ℂ:=Icoeff c 1
def besselB(c:ℝ):ℂ:=Icoeff c 3
def regB(c:ℝ)(w:ℂ):ℂ:=besselA c+w^2*tailRegular c 1 w

def Arem(c:ℝ)(w:ℂ):ℂ:=w*(tailRegular c 2 w+regB c w)
def Brem(c:ℝ)(w:ℂ):ℂ:=2*w*tailRegular c 1 w
def Crem(c:ℝ)(w:ℂ):ℂ:=
  w^2*((regB c w)^2-(tailRegular c 1 w)^2)+2*besselA c*regB c w
def Drem(c:ℝ)(w:ℂ):ℂ:=w*(tailRegular c 2 w-regB c w)

def disc(c:ℝ)(ε z:ℂ)(i j:Fin 4):ℂ:=
  actualP c 1 ε z i*actualP c 1 ε z⁻¹ j-
  actualP c 1 ε z j*actualP c 1 ε z⁻¹ i

theorem source_Ps(c:ℝ)(ε z:ℂ)(C:0<c)(Z:z≠0):
    actualP c 1 ε z =
      ![ε*z⁻¹,ε*(besselA c-z*oddMinus c z),
        ε*(z⁻¹-z),ε*((z-z⁻¹)*oddMinus c z-2*besselA c)]:=by
  have H:=head_tail c 1 z⁻¹ C
  simp only [oddHead,Finset.sum_range_one,Nat.mul_zero,Nat.zero_add,pow_one] at H
  change oddMinus c z=Icoeff c 1*z⁻¹+oddTail c 1 z⁻¹ at H
  funext i
  fin_cases i
  · simp [actualP,Pone]
  · change Ptwo c 1 ε z=ε*(besselA c-z*oddMinus c z)
    unfold Ptwo besselA
    rw [pow_one]
    rw [show oddTail c 1 z⁻¹=oddMinus c z-Icoeff c 1*z⁻¹ by rw [H];ring]
    field_simp [Z] <;> ring
  · simp [actualP,Pthree]
  · change Pfour c 1 ε z=ε*((z-z⁻¹)*oddMinus c z-2*besselA c)
    rw [twist_two_source _ _ _ Z]
    unfold besselA
    ring

theorem minus_reg(c:ℝ)(z:ℂ)(C:0<c):
    oddMinus c z=z⁻¹*regB c z⁻¹:=by
  unfold oddMinus
  have H:=head_tail c 1 z⁻¹ C
  simp only [oddHead,Finset.sum_range_one,Nat.mul_zero,Nat.zero_add,pow_one] at H
  rw [H,oddTail_factored]
  unfold regB besselA
  ring

theorem all_source_rows(c:ℝ)(ε z:ℂ)(C:0<c)(Z:z≠0):
    let w:=z⁻¹
    let S:=Complex.sinh ((c:ℂ)*(z+z⁻¹))
    disc c ε z 0 1=ε^2*((besselA c+besselB c)*w+w^2*Arem c w-S*w^2) ∧
    disc c ε z 0 2=ε^2*(z^2-w^2) ∧
    disc c ε z 0 3= -disc c ε z 0 1+ε^2*(w^2*Brem c w+besselA c*(z+w)-S) ∧
    disc c ε z 1 2=disc c ε z 0 3 ∧
    disc c ε z 1 3=ε^2*((besselA c)^2+w^2*Crem c w+
      S*((besselB c-besselA c)*w+w^2*Drem c w)) ∧
    disc c ε z 2 3=2*disc c ε z 0 3+S*disc c ε z 0 2:=by
  dsimp only
  have P:=source_Ps c ε z C Z
  have Q:=source_Ps c ε z⁻¹ C (inv_ne_zero Z)
  have S:=sinh_projection c z C Z
  have E:oddMinus c z⁻¹=Complex.sinh ((c:ℂ)*(z+z⁻¹))-oddMinus c z:=by
    unfold oddMinus at *
    rw [inv_inv,S]
    ring
  rw [inv_inv,E] at Q
  have R:=minus_reg c z C
  have T:=tail_regular_shift c 1 z⁻¹ C
  change tailRegular c 1 z⁻¹=besselB c+(z⁻¹)^2*tailRegular c 2 z⁻¹ at T
  unfold disc
  rw [P,Q,R]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  unfold Arem Brem Crem Drem regB
  rw [T]
  generalize Complex.sinh ((c:ℂ)*(z+z⁻¹))=sh
  constructor
  · field_simp [Z];ring
  constructor
  · field_simp [Z];ring
  constructor
  · field_simp [Z];ring
  constructor
  · field_simp [Z];ring
  constructor
  · field_simp [Z];ring
  · field_simp [Z];ring

#print axioms all_source_rows
end AdS5CFT4.Perturbative.QSC.SmallSpin
