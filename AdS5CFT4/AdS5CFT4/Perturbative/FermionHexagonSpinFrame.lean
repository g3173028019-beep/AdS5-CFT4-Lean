import AdS5CFT4.Perturbative.FermionFiniteGPhysicalShell

/-! Actual two-fermion hexagon from Caetano--Fleury Eq.(3.6),
(3.4), (A.2),(A.11),(A.13),(A.18). The specified two crossings
and source matrix element are inputs; no proof of dressing crossing
on all sheets. The spin-frame phase is important: a missing
exp(ip_v/2) would not match the physical fermionic S matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep

def hexScalar(xp xm yp ym σ:ℂ):ℂ:=
  (xm-ym)/(xm-yp)*(1-xm⁻¹*yp⁻¹)/(1-xp⁻¹*yp⁻¹)/σ

-- For −4γ of the second excitation the roots return while its η
-- acquires the sign from two applications of η^(−2γ)=−iη/x⁺.
def crossEta(η x:ℂ):ℂ:=-I*η/x
theorem double_cross_eta(η x:ℂ)(X:x≠0):crossEta (crossEta η x) x⁻¹= -η:=by
  unfold crossEta
  field_simp [X]
  <;> simp [Complex.I_mul_I]

-- K in the original string frame, including the source tilde ηs.
def Kf(xp xm ym ηx ηy zx zy:ℂ):ℂ:=(xp-xm)/(ym-xp)*((ηy*zx)/(ηx*zy))
-- zx=exp(ip_x/2), zy=exp(ip_y/2); spin frame (N1,N2,N3)=(1,1,0)
-- gives actual conversion h_spin=zy*h_string.
def fermionRawHex(xp xm yp ym ηx ηy zx zy σ:ℂ):ℂ:=
  zy*((-I)/hexScalar yp ym xp xm σ⁻¹*Kf xp xm ym ηx (-ηy) zx zy)
def fermionSpinHex(xp xm yp ym ηx ηy σ:ℂ):ℂ:=
  -(ηx*ηy)*(1-xp⁻¹*yp⁻¹)/((ym-xm)*(1-ym⁻¹*xp⁻¹))/σ

theorem actual_fermion_spin_quotient(xp xm yp ym ηx ηy zx zy σ:ℂ)
    (X:ηx≠0)(Z:zx≠0)(W:zy≠0)(S:σ≠0)
    (A:ym-xm≠0)(B:ym-xp≠0)
    (P:1-ym⁻¹*xp⁻¹≠0)(Q:1-yp⁻¹*xp⁻¹≠0)
    (H:ηx^2=zx*I*(xm-xp)):
    fermionRawHex xp xm yp ym ηx ηy zx zy σ=
      fermionSpinHex xp xm yp ym ηx ηy σ:=by
  have E:I*(xp-xm)*zx= -ηx^2:=by rw [H];ring
  have C:fermionRawHex xp xm yp ym ηx ηy zx zy σ=
      (I*(xp-xm)*zx/ηx)*ηy*(1-xp⁻¹*yp⁻¹)/((ym-xm)*(1-ym⁻¹*xp⁻¹))/σ:=by
    unfold fermionRawHex Kf hexScalar
    rw [show xp⁻¹*yp⁻¹=yp⁻¹*xp⁻¹ by ring]
    field_simp [X,Z,W,S,A,B,P,Q]
    <;> ring
  rw [C,E]
  unfold fermionSpinHex
  field_simp [X,S,A,P]
  <;> ring

theorem fermion_spin_watson(xp xm yp ym ηx ηy σ:ℂ)
    (X:ηx≠0)(Y:ηy≠0)(S:σ≠0)
    (A:ym-xm≠0)(P:1-xm⁻¹*yp⁻¹≠0)(Q:1-ym⁻¹*xp⁻¹≠0)
    (R:1-xp⁻¹*yp⁻¹≠0):
    fermionSpinHex xp xm yp ym ηx ηy σ/
      fermionSpinHex yp ym xp xm ηy ηx σ⁻¹=
        -(1-xm⁻¹*yp⁻¹)/(1-xp⁻¹*ym⁻¹)/σ^2:=by
  have B:xm-ym≠0:=sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp A))
  have U:1-yp⁻¹*xp⁻¹≠0:=by simpa [mul_comm] using R
  have V:1-xp⁻¹*ym⁻¹≠0:=by simpa [mul_comm] using Q
  unfold fermionSpinHex
  field_simp [X,Y,S,A,B,P,Q,R,U,V]
  <;> ring

#print axioms double_cross_eta
#print axioms actual_fermion_spin_quotient
#print axioms fermion_spin_watson
end AdS5CFT4.Perturbative.BetheFiniteG
