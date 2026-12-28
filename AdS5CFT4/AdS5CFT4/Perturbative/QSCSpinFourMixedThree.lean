import AdS5CFT4.Perturbative.QSCSpinFourTwoLoopReadout
/-! # Third spectral derivative of the first coupling correction
Differentiate Q₁/Q₀ through the actual product rule. The three
recurrences follow by quotient differentiation on the nonzero patch;
this avoids an unverified expanded high-degree rational expression. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC
open Complex

def Q4nextSecond(_u:ℂ):ℂ:= -768/49
theorem next_prime_derivative(u:ℂ):HasDerivAt Q4nextPrime (Q4nextSecond u) u:=by
  unfold Q4nextPrime Q4nextSecond
  simpa using (hasDerivAt_id' u).const_mul (-768/49:ℂ)
theorem next_second_derivative(u:ℂ):HasDerivAt Q4nextSecond 0 u:=hasDerivAt_const u _

def ratioD0(u:ℂ):ℂ:=Q4next u/Q4 u
def ratioD1(u:ℂ):ℂ:=(Q4nextPrime u-ratioD0 u*Q4prime u)/Q4 u
def ratioD2(u:ℂ):ℂ:=(Q4nextSecond u-ratioD0 u*Q4second u-2*ratioD1 u*Q4prime u)/Q4 u
def ratioD3(u:ℂ):ℂ:=(-ratioD0 u*Q4third u-3*ratioD1 u*Q4second u-3*ratioD2 u*Q4prime u)/Q4 u

theorem ratioD1_eq(u:ℂ):ratioD1 u=mixedLD u:=by
  unfold ratioD1 ratioD0 mixedLD
  by_cases N:Q4 u=0
  · simp [N]
  · field_simp [N] <;>ring

theorem ratioD0_jet {u:ℂ}(N:Q4 u≠0):HasDerivAt ratioD0 (ratioD1 u) u:=by
  unfold ratioD0 ratioD1
  convert (next_prime u).div (Q4_HasDerivAt u) N using 1
  unfold ratioD0
  field_simp [N] <;>ring

theorem ratioD1_jet {u:ℂ}(N:Q4 u≠0):HasDerivAt ratioD1 (ratioD2 u) u:=by
  have A:=next_prime_derivative u
  have B:HasDerivAt ratioD0 (ratioD1 u) u:=ratioD0_jet N
  have C:=prime_derivative u
  have D:=Q4_HasDerivAt u
  unfold ratioD1
  convert (A.sub (B.mul C)).div D N using 1
  unfold ratioD2 ratioD1
  simp only [Pi.sub_apply,Pi.mul_apply]
  field_simp [N] <;>ring

theorem ratioD2_jet {u:ℂ}(N:Q4 u≠0):HasDerivAt ratioD2 (ratioD3 u) u:=by
  have A:=next_second_derivative u
  have B:HasDerivAt ratioD0 (ratioD1 u) u:=ratioD0_jet N
  have C:=second_derivative u
  have D:HasDerivAt ratioD1 (ratioD2 u) u:=ratioD1_jet N
  have E:=prime_derivative u
  have F:=Q4_HasDerivAt u
  unfold ratioD2
  convert ((A.sub (B.mul C)).sub ((D.mul E).const_mul (2:ℂ))).div F N using 1
  · funext x
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.div_apply]
    ring
  · unfold ratioD3 ratioD2
    simp only [Pi.mul_apply,Pi.sub_apply]
    field_simp [N] <;>ring

end AdS5CFT4.Perturbative.QSC
#print axioms AdS5CFT4.Perturbative.QSC.ratioD2_jet
