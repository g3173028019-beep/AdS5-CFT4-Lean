import AdS5CFT4.Perturbative.QSCHahnReadout
import AdS5CFT4.Perturbative.QSCPMuBaxter
import AdS5CFT4.Perturbative.TwistTwoEulerRows
/-! # General-spin actual weak Pμ pair and independent gauge readout
The physical leading hierarchy P1=0, P2=1/u, P3=−i S(S+1)
is the given asymptotic QSC gauge. Recover the literal first two
rows from the proved general-spin Baxter polynomial. Compare the independent one-loop gauge
harmonic sum. This does not solve the other three Pμ rows or finite-g
gluing at arbitrary spin. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Finset

def p2(u:ℂ):ℂ:=1/u
def p3(S:ℕ)(_u:ℂ):ℂ:= -I*(S:ℂ)*(S+1:ℂ)

theorem actual_transfer(S:ℕ){u:ℂ}(M:u-I/2≠0)(P:u+I/2≠0):
    transfer p2 (p3 S) u=2*u^2-(S:ℂ)*(S+1:ℂ)-1/2:=by
  unfold transfer pairTransfer minus plus p2 p3
  have A:(-I*(S:ℂ)*(S+1:ℂ))/(1/(u-I/2))=(-I*(S:ℂ)*(S+1:ℂ))*(u-I/2):=by field_simp [M]
  have B:(-I*(S:ℂ)*(S+1:ℂ))/(1/(u+I/2))=(-I*(S:ℂ)*(S+1:ℂ))*(u+I/2):=by field_simp [P]
  have C:1/(1/(u-I/2))^2=(u-I/2)^2:=by rw [div_pow,one_pow];field_simp [M]
  have D:1/(1/(u+I/2))^2=(u+I/2)^2:=by rw [div_pow,one_pow];field_simp [P]
  rw [A,B,C,D]
  ring_nf
  rw [I_sq]
  ring

theorem actual_QSC_Baxter(S:ℕ){u:ℂ}(M:u-I/2≠0)(P:u+I/2≠0):
    Baxter p2 (p3 S) (q S) u=0:=by
  unfold Baxter
  rw [actual_transfer S M P]
  unfold minus plus p2
  rw [div_pow,one_pow,div_pow,one_pow]
  simp only [div_eq_mul_inv,one_mul,inv_inv]
  linear_combination actual_baxter S u

def mu1(S:ℕ)(u:ℂ):ℂ:=q S (u-I/2)
def mu2(S:ℕ)(u:ℂ):ℂ:=rebuild (p2 u) (p3 S u) (mu1 S u) (mu1 S (u+I))
theorem mu_first(S:ℕ){u:ℂ}(U:u≠0):mu1 S (u+I)=
    (1-p2 u*p3 S u)*mu1 S u+(p2 u)^2*mu2 S u:=
  rebuild_first (by simp [p2,U])

theorem mu_second(S:ℕ){u:ℂ}(U:u≠0)(V:u+I≠0):
    mu2 S (u+I)= -(p3 S u)^2*mu1 S u+(1+p2 u*p3 S u)*mu2 S u:=by
  unfold mu2
  apply rebuild_second (by simp [p2,U]) (by simp [p2,V])
  have M:u+I/2-I/2≠0:=by rwa [show u+I/2-I/2=u by ring]
  have P:u+I/2+I/2≠0:=by rwa [show u+I/2+I/2=u+I by ring]
  have T:=actual_QSC_Baxter S M P
  unfold Baxter transfer plus minus at T
  rw [show u+I/2-I/2=u by ring,show u+I/2+I/2=u+I by ring,
    show u+I/2-I=u-I/2 by ring,show u+I/2+I=u+I+I-I/2 by ring] at T
  have E:=sub_eq_zero.mp T
  simpa [mu1,show u+I-I/2=u+I/2 by ring] using E

theorem actual_gauge_harmonic(S:ℕ):(harmonic S:ℝ)=TwistTwo.H S:=by
  induction S with
  | zero=>simp [harmonic,TwistTwo.H]
  | succ S ih=>
    rw [harmonic_succ,TwistTwo.H_succ]
    push_cast
    rw [ih]
    simp [TwistTwo.pos,one_div]

theorem actual_dictionary(M:ℕ)(g:ℝ):
    2*I*(g:ℂ)^2*(qPrime (2*M) (I/2)/q (2*M) (I/2)-qPrime (2*M) (-I/2)/q (2*M) (-I/2))=
      ((8*g^2*TwistTwo.H (2*M):ℝ):ℂ):=by
  rw [exact_gamma,←actual_gauge_harmonic]
  push_cast
  ring


end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.actual_QSC_Baxter
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.mu_second
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.actual_dictionary
