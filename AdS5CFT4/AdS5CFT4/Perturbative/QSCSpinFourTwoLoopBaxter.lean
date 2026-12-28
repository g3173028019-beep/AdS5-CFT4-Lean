import AdS5CFT4.Perturbative.QSCSpinFourBaxter
/-! # L=2, S=4 next-to-leading Baxter equation, monic branch
Physical input: Kotikov--Rej--Zieme arXiv:0810.0691 Eq.(3.5), the
perturbative asymptotic long-range Baxter equation (g²=λ/(16π²)).
Use the actual independently solved Q4 and its physical leading γ=50/3.
Solve the complete next-order polynomial equations, including the
constant transfer correction; no two-loop anomalous dimension input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC
open Complex

def nextQuartic(a b u:ℂ):ℂ:=a*u^2+b

def nextLeft(a b u:ℂ):ℂ:=(u+I/2)^2*nextQuartic a b (u+I)+
  (u-I/2)^2*nextQuartic a b (u-I)-T4 u*nextQuartic a b u

def nextRight(c u:ℂ):ℂ:=(2-I*(25/3)*(u+I/2))*Q4 (u+I)+
  (2+I*(25/3)*(u-I/2))*Q4 (u-I)+c*Q4 u

theorem nextLeft_poly(a b u:ℂ):nextLeft a b u=14*a*u^2+a/2+20*b:=by
  unfold nextLeft nextQuartic T4
  ring_nf
  simp only [I_sq,I_pow_three,I_pow_four]
  ring

theorem nextRight_poly(c u:ℂ):nextRight c u=(c+79)*u^4+
    (-13*c/14-2563/14)*u^2+27*c/560+13653/560:=by
  unfold nextRight Q4 evenQuartic
  ring_nf
  have I6:I^6= -1:=by rw [show 6=4+2 by decide,pow_add,I_pow_four,I_sq,one_mul]
  simp only [I_sq,I_pow_three,I_pow_four,I6]
  ring

theorem next_unique {a b c:ℂ}(H:∀u,nextLeft a b u=nextRight c u):
    a= -384/49 ∧ b=60/49 ∧ c= -79:=by
  have A:=H 0
  have B:=H 1
  have C:=H 2
  rw [nextLeft_poly,nextRight_poly] at A B C
  norm_num at A B C
  have CC:c= -79:=by linear_combination (C-4*B+3*A)/(-12:ℂ)
  rw [CC] at A B
  have AA:a= -384/49:=by linear_combination (B-A)/14
  rw [AA] at A
  have BB:b=60/49:=by linear_combination A/20
  exact ⟨AA,BB,CC⟩

def Q4next(u:ℂ):ℂ:=nextQuartic (-384/49) (60/49) u
def T4next:ℂ:= -79

theorem next_full_equation(u:ℂ):nextLeft (-384/49) (60/49) u=nextRight T4next u:=by
  rw [nextLeft_poly,nextRight_poly]
  unfold T4next
  ring

theorem transfer_asymptotic_charge:T4next= -(4+(50/3)*(2*4+1)/2):=by norm_num [T4next]

/-- Actual monic perturbative packet, solving the literal source
two-loop equation (coefficient of t=g²), with its next-order remainder
kept rather than claiming an exact finite-coupling Baxter equation. -/
def Q4packet(t u:ℂ):ℂ:=Q4 u+t*Q4next u
def fullLeft(t u:ℂ):ℂ:=((u+I/2)^2-t*(2-I*(25/3)*(u+I/2)))*Q4packet t (u+I)+
    ((u-I/2)^2-t*(2+I*(25/3)*(u-I/2)))*Q4packet t (u-I)-(T4 u+t*T4next)*Q4packet t u
def residualNext(u:ℂ):ℂ:= -((2-I*(25/3)*(u+I/2))*Q4next (u+I)+
    (2+I*(25/3)*(u-I/2))*Q4next (u-I)+T4next*Q4next u)

theorem exact_packet_remainder(t u:ℂ):fullLeft t u=t^2*residualNext u:=by
  unfold fullLeft residualNext Q4packet
  have A:=Q4_Baxter u
  have B:=next_full_equation u
  unfold nextLeft nextRight Q4next at *
  linear_combination A+t*B

theorem Q4packet_even(t u:ℂ):Q4packet t (-u)=Q4packet t u:=by
  unfold Q4packet Q4next nextQuartic
  rw [Q4_even]
  ring

end AdS5CFT4.Perturbative.QSC
#print axioms AdS5CFT4.Perturbative.QSC.next_unique
#print axioms AdS5CFT4.Perturbative.QSC.exact_packet_remainder
