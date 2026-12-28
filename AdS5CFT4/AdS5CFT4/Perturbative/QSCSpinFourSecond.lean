import AdS5CFT4.Perturbative.QSCSpinFourPsi
/-! # Second genuine QSC homogeneous solution and nonzero Casoratian
Use the actual summable Ψ kernel rather than an abstract inverse
difference operator. This is precisely the homogeneous freedom of
the inhomogeneous Baxter inversion (52)--(56), on Im u≥1. It does not
by itself impose the physical global gluing or remove poles on every
sheet. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC
open Complex Real

def secondQ(u:ℂ):ℂ:=minusQ u*psi u

theorem shifted_polynomial(u:ℂ):
    u^2*minusQ u+(u+I)^2*minusQ (u+2*I)-T4 (u+I/2)*minusQ (u+I)=0:=by
  unfold minusQ
  rw [show u+2*I-I/2=u+I/2+I by ring,show u+I-I/2=u+I/2 by ring]
  have H:=Q4_Baxter (u+I/2)
  rw [show u+I/2+I/2=u+I by ring,show u+I/2-I/2=u by ring,
    show u+I/2-I=u-I/2 by ring] at H
  linear_combination H

theorem up_im {u:ℂ}(U:1≤u.im):1≤(u+I).im:=by simp;linarith
theorem shifted_minus(u:ℂ):minusQ (u+I)=plusQ u:=by
  unfold minusQ plusQ;congr 1;ring
theorem shifted_minus2(u:ℂ):minusQ (u+2*I)=plusQ (u+I):=by
  unfold minusQ plusQ;congr 1;ring

theorem second_casoratian {u:ℂ}(U:1≤u.im):
    u^2*(minusQ u*secondQ (u+I)-minusQ (u+I)*secondQ u)= -1:=by
  obtain ⟨N,M,P⟩:=upper_nonzero U
  unfold secondQ
  rw [shifted_minus]
  rw [show u^2*(minusQ u*(plusQ u*psi (u+I))-plusQ u*(minusQ u*psi u))=
      -(u^2*minusQ u*plusQ u)*(psi u-psi (u+I)) by ring,psi_shift U]
  unfold psiKernel
  field_simp [N,M,P]

theorem second_homogeneous {u:ℂ}(U:1≤u.im):
    u^2*secondQ u+(u+I)^2*secondQ (u+2*I)-T4 (u+I/2)*secondQ (u+I)=0:=by
  have U1:=up_im U
  obtain ⟨N,M,P⟩:=upper_nonzero U
  obtain ⟨N1,M1,P1⟩:=upper_nonzero U1
  have S0:=psi_shift U
  have S1:=psi_shift U1
  rw [show u+I+I=u+2*I by ring] at S1
  unfold secondQ
  calc
    _=(u^2*minusQ u+(u+I)^2*minusQ (u+2*I)-T4 (u+I/2)*minusQ (u+I))*psi (u+I)
      +u^2*minusQ u*(psi u-psi (u+I))-(u+I)^2*minusQ (u+2*I)*(psi (u+I)-psi (u+2*I)):=by ring
    _=_:=by
      rw [shifted_polynomial,zero_mul,zero_add,S0,S1,shifted_minus2]
      unfold psiKernel
      rw [shifted_minus]
      field_simp [N,M,P,N1,P1] <;> ring

theorem linear_independent_at_shift {u:ℂ}(U:1≤u.im) {a b:ℂ}
    (A:a*minusQ u+b*secondQ u=0)
    (B:a*minusQ (u+I)+b*secondQ (u+I)=0):
    a=0∧b=0:=by
  have H:=second_casoratian U
  have E:b*(u^2*(minusQ u*secondQ (u+I)-minusQ (u+I)*secondQ u))=0:=by
    linear_combination (norm:=ring) (u^2*minusQ u)*B-(u^2*minusQ (u+I))*A
  rw [H,mul_neg_one] at E
  have BB:b=0:=neg_eq_zero.mp E
  have M:minusQ u≠0:=(upper_nonzero U).2.1
  rw [BB,zero_mul,add_zero] at A
  exact ⟨(mul_eq_zero.mp A).resolve_right M,BB⟩

end AdS5CFT4.Perturbative.QSC
#print axioms AdS5CFT4.Perturbative.QSC.second_homogeneous
#print axioms AdS5CFT4.Perturbative.QSC.second_casoratian
#print axioms AdS5CFT4.Perturbative.QSC.linear_independent_at_shift
