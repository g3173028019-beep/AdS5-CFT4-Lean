import AdS5CFT4.Perturbative.QSCPMuBaxter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
/-! # The first independent non-Konishi QSC example: L=2, S=4
The leading regular, parity-even, monic polynomial Q must solve (34)
of arXiv:1411.4758 with P2=1/u and P3 constant. Solve its literal
coefficient constraints, recover zero momentum and the exact
one-loop spectral readout, not a fitted dispersion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC
open Complex

def evenQuartic(a b u:ℂ):ℂ:=u^4+a*u^2+b
def bResidual(a b c u:ℂ):ℂ:=
    (u+I/2)^2*evenQuartic a b (u+I)+(u-I/2)^2*evenQuartic a b (u-I)-
    (2*u^2+c)*evenQuartic a b u

theorem residual_polynomial(a b c u:ℂ):
    bResidual a b c u=(-c-41/2)*u^4+(-a*c-13*a/2+13)*u^2+
      (a/2-b*c-b/2-1/2):=by
  unfold bResidual evenQuartic
  ring_nf
  have I6:I^6= -1:=by rw [show 6=4+2 by decide,pow_add,I_pow_four,I_sq,one_mul]
  simp only [I_sq,I_pow_three,I_pow_four,I6] <;>ring

theorem unique_monic_even {a b c:ℂ}(H:∀u,bResidual a b c u=0):
    a= -13/14 ∧ b=27/560 ∧ c= -41/2:=by
  have A:=H 0
  have B:=H 1
  have C:=H 2
  rw [residual_polynomial] at A B C
  norm_num at A B C
  have CC:c= -41/2:=by linear_combination (C-4*B+3*A)/(-12:ℂ)
  rw [CC] at A B
  have AA:a= -13/14:=by linear_combination (B-A)/(14:ℂ)
  rw [AA] at A
  have BB:b=27/560:=by linear_combination A/(20:ℂ)
  exact ⟨AA,BB,CC⟩

def Q4(u:ℂ):ℂ:=evenQuartic (-13/14) (27/560) u
def T4(u:ℂ):ℂ:=2*u^2-41/2
def P2(u:ℂ):ℂ:=1/u
def P3(_u:ℂ):ℂ:= -20*I

theorem Q4_Baxter(u:ℂ):
    (u+I/2)^2*Q4 (u+I)+(u-I/2)^2*Q4 (u-I)=T4 u*Q4 u:=by
  apply sub_eq_zero.mp
  rw [show T4 u=2*u^2+(-41/2:ℂ) by unfold T4;ring]
  change bResidual (-13/14) (27/560) (-41/2) u=0
  rw [residual_polynomial]
  ring

theorem Q4_actual_transfer {u:ℂ}(Mm:u-I/2≠0)(Mp:u+I/2≠0):
    transfer P2 P3 u=T4 u:=by
  unfold transfer pairTransfer plus minus P2 P3
  have A:(-20*I)/(1/(u-I/2))=(-20*I)*(u-I/2):=by field_simp [Mm]
  have B:(-20*I)/(1/(u+I/2))=(-20*I)*(u+I/2):=by field_simp [Mp]
  have C:1/(1/(u-I/2))^2=(u-I/2)^2:=by rw [div_pow,one_pow];field_simp [Mm]
  have D:1/(1/(u+I/2))^2=(u+I/2)^2:=by rw [div_pow,one_pow];field_simp [Mp]
  rw [A,B,C,D]
  unfold T4
  ring_nf
  rw [I_sq]
  ring

theorem Q4_actual_Baxter {u:ℂ}(Mm:u-I/2≠0)(Mp:u+I/2≠0):
    Baxter P2 P3 Q4 u=0:=by
  unfold Baxter
  rw [Q4_actual_transfer Mm Mp]
  unfold minus plus P2
  rw [div_pow,one_pow,div_pow,one_pow]
  simp only [div_eq_mul_inv,one_mul,inv_inv]
  linear_combination Q4_Baxter u

theorem Q4_even(u:ℂ):Q4 (-u)=Q4 u:=by unfold Q4 evenQuartic;ring
theorem at_plus:Q4 (I/2)=12/35:=by unfold Q4 evenQuartic;ring_nf;simp only [I_sq,I_pow_three,I_pow_four] <;>ring
theorem at_minus:Q4 (-I/2)=12/35:=by rw [show -I/2= -(I/2) by ring,Q4_even,at_plus]
theorem zero_momentum:Q4 (I/2)/Q4 (-I/2)=1:=by rw [at_plus,at_minus];norm_num

def Q4prime(u:ℂ):ℂ:=4*u^3-13*u/7
theorem Q4_HasDerivAt(u:ℂ):HasDerivAt Q4 (Q4prime u) u:=by
  have A:HasDerivAt (fun x:ℂ=>x^4) (4*u^3) u:=by simpa using hasDerivAt_pow 4 u
  have B:HasDerivAt (fun x:ℂ=>x^2) (2*u) u:=by simpa using hasDerivAt_pow 2 u
  have H:HasDerivAt (fun x:ℂ=>x^4+(-13/14)*x^2+27/560)
    (4*u^3+(-13/14)*(2*u)) u:=(A.add (B.const_mul (-13/14))).add_const (27/560)
  have E:(4*u^3+(-13/14)*(2*u))=Q4prime u:=by unfold Q4prime;ring
  exact E ▸ H
theorem prime_plus:Q4prime (I/2)= -10*I/7:=by unfold Q4prime;ring_nf;simp only [I_sq,I_pow_three,I_pow_four] <;>ring
theorem prime_minus:Q4prime (-I/2)=10*I/7:=by unfold Q4prime;ring_nf;simp only [I_sq,I_pow_three,I_pow_four] <;>ring

theorem one_loop_readout (g:ℂ):
    2*I*g^2*(Q4prime (I/2)/Q4 (I/2)-Q4prime (-I/2)/Q4 (-I/2))=(50/3)*g^2:=by
  rw [at_plus,at_minus,prime_plus,prime_minus]
  ring_nf
  rw [I_sq]
  ring

end AdS5CFT4.Perturbative.QSC
#print axioms AdS5CFT4.Perturbative.QSC.unique_monic_even
#print axioms AdS5CFT4.Perturbative.QSC.Q4_actual_Baxter
#print axioms AdS5CFT4.Perturbative.QSC.Q4_HasDerivAt
#print axioms AdS5CFT4.Perturbative.QSC.one_loop_readout
