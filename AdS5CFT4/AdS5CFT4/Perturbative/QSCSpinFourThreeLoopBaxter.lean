import AdS5CFT4.Perturbative.QSCSpinFourTwoLoopReadout
/-! # Actual L=2 S=4 next correction from the long-range three-loop equation
Physical input arXiv:0810.0691 (3.17)--(3.18), checked PDF. The
source's lower anomalous dimensions, signed sum and both lower polynomials
are evaluated independently in previous leaves. Crucially, remove
the apparent double and simple poles at ±i/2 by exact polynomial
divisibility, not by totalized fractions at their zeros. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC
open Complex

def K24:ℂ:=(50/3)^2/8-4*(TwistTwo.alt 2 4:ℂ)
theorem K24_value:K24=455/12:=by
  norm_num [K24,TwistTwo.alt,TwistTwo.pos,TwistTwo.chi,Finset.sum_range_succ]

theorem K24_log_check:K24=(50/3)^2/8+logD2 (I/2):=by
  rw [K24_value]
  unfold logD2 logD1 Q4second
  rw [at_plus,prime_plus]
  ring_nf
  rw [I_sq]
  ring

def zPlus(u:ℂ):ℂ:=u+I/2
def zMinus(u:ℂ):ℂ:=u-I/2
def thirdPPlus(u:ℂ):ℂ:=1/zPlus u^2+I*(25/3)/zPlus u+K24-I*(spectralFour/2)*zPlus u
def thirdPMinus(u:ℂ):ℂ:=1/zMinus u^2-I*(25/3)/zMinus u+K24+I*(spectralFour/2)*zMinus u

def thirdSingPlus(u:ℂ):ℂ:=Q4 (u+I)-Q4 u+I*(25/3)*zPlus u*Q4 (u+I)
def thirdSingMinus(u:ℂ):ℂ:=Q4 (u-I)-Q4 u-I*(25/3)*zMinus u*Q4 (u-I)
def thirdPolyPlus(u:ℂ):ℂ:=25*I*u^3/3-175*u^2/6-3289*I*u/84+1413/56
def thirdPolyMinus(u:ℂ):ℂ:= -25*I*u^3/3-175*u^2/6+3289*I*u/84+1413/56

theorem third_plus_factor(u:ℂ):thirdSingPlus u=zPlus u^2*thirdPolyPlus u:=by
  unfold thirdSingPlus zPlus thirdPolyPlus Q4 evenQuartic
  ring_nf
  simp only [I_sq,I_pow_three,I_pow_four,
    show I^5=I by rw [show (5:ℕ)=4+1 by decide,pow_add,I_pow_four,pow_one,one_mul],
    show I^6= -1 by rw [show (6:ℕ)=4+2 by decide,pow_add,I_pow_four,I_sq,one_mul]]
  ring

theorem third_minus_factor(u:ℂ):thirdSingMinus u=zMinus u^2*thirdPolyMinus u:=by
  unfold thirdSingMinus zMinus thirdPolyMinus Q4 evenQuartic
  ring_nf
  simp only [I_sq,I_pow_three,I_pow_four,
    show I^5=I by rw [show (5:ℕ)=4+1 by decide,pow_add,I_pow_four,pow_one,one_mul],
    show I^6= -1 by rw [show (6:ℕ)=4+2 by decide,pow_add,I_pow_four,I_sq,one_mul]]
  ring

def thirdRight(u:ℂ):ℂ:=(2-I*(25/3)*zPlus u)*Q4next (u+I)+
    (2+I*(25/3)*zMinus u)*Q4next (u-I)+T4next*Q4next u+
    thirdPPlus u*Q4 (u+I)+thirdPMinus u*Q4 (u-I)-
    (spectralFour*9/2+2*K24+1/zPlus u^2+1/zMinus u^2)*Q4 u

def thirdRegular(u:ℂ):ℂ:=(2-I*(25/3)*zPlus u)*Q4next (u+I)+
    (2+I*(25/3)*zMinus u)*Q4next (u-I)+T4next*Q4next u+
    thirdPolyPlus u+thirdPolyMinus u+
    (K24-I*(spectralFour/2)*zPlus u)*Q4 (u+I)+
    (K24+I*(spectralFour/2)*zMinus u)*Q4 (u-I)-
    (spectralFour*9/2+2*K24)*Q4 u

theorem thirdRight_regular {u:ℂ}(A:zPlus u≠0)(B:zMinus u≠0):
    thirdRight u=thirdRegular u:=by
  have P:thirdSingPlus u/zPlus u^2=thirdPolyPlus u:=by
    rw [third_plus_factor]
    field_simp [A]
  have M:thirdSingMinus u/zMinus u^2=thirdPolyMinus u:=by
    rw [third_minus_factor]
    field_simp [B]
  unfold thirdRight thirdRegular thirdPPlus thirdPMinus
  rw [←P,←M]
  unfold thirdSingPlus thirdSingMinus
  ring_nf
  field_simp [A,B] <;>ring

theorem third_regular_poly(u:ℂ):thirdRegular u=(14740/147)*u^2+7785/49:=by
  unfold thirdRegular
  rw [K24_value,actual_two_loop_readout]
  unfold Q4next nextQuartic T4next thirdPolyPlus thirdPolyMinus Q4 evenQuartic zPlus zMinus
  ring_nf
  have I6:I^6= -1:=by rw [show 6=4+2 by decide,pow_add,I_pow_four,I_sq,one_mul]
  simp only [I_sq,I_pow_three,I_pow_four,I6]
  ring

theorem third_unique {a b:ℂ}(H:∀u,zPlus u≠0→zMinus u≠0→nextLeft a b u=thirdRight u):
    a=7370/1029 ∧ b=7990/1029:=by
  have R0: zPlus 0≠0 ∧ zMinus 0≠0:=by unfold zPlus zMinus;constructor <;> exact (by norm_num [I_ne_zero])
  have R1:zPlus 1≠0 ∧ zMinus 1≠0:=by
    constructor <;>intro E <;> have K:=congrArg Complex.re E <;>
      norm_num [zPlus,zMinus,Complex.add_re,Complex.sub_re,Complex.div_re] at K
  have A:=H 0 R0.1 R0.2
  have B:=H 1 R1.1 R1.2
  rw [nextLeft_poly,thirdRight_regular R0.1 R0.2,third_regular_poly] at A
  rw [nextLeft_poly,thirdRight_regular R1.1 R1.2,third_regular_poly] at B
  norm_num at A B
  have E:a=7370/1029:=by linear_combination (B-A)/14
  rw [E] at A
  exact ⟨E,by linear_combination A/20⟩

def Q4thirdOrder(u:ℂ):ℂ:=nextQuartic (7370/1029) (7990/1029) u

theorem third_full_equation {u:ℂ}(A:zPlus u≠0)(B:zMinus u≠0):
    nextLeft (7370/1029) (7990/1029) u=thirdRight u:=by
  rw [nextLeft_poly,thirdRight_regular A B,third_regular_poly]
  ring

end AdS5CFT4.Perturbative.QSC
#print axioms AdS5CFT4.Perturbative.QSC.thirdRight_regular
#print axioms AdS5CFT4.Perturbative.QSC.third_unique
#print axioms AdS5CFT4.Perturbative.QSC.third_full_equation
