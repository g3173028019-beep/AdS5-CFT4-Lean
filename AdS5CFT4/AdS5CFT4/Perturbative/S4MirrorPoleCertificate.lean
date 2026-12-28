import AdS5CFT4.Perturbative.S4MirrorKinematicJet
/-! # Exact kinematic pole coefficient and telescoping certificate
From the actual low polynomial coefficients and the cubic inverse
denominator recurrence derive a3. Its rational difference is a
polynomial identity in Q, independently checked by Lean. No symbolic
contour closure, all-sector cancellation or ζ coefficient is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex

def certNumer(q:ℂ):ℂ:=
  n3 q*d0 q^3-n2 q*d1 q*d0 q^2+
  n1 q*(d1 q^2*d0 q-d2 q*d0 q^2)+
  n0 q*(-d1 q^3+2*d1 q*d2 q*d0 q-d3 q*d0 q^2)

theorem a3_numerator {q:ℂ}(D0:d0 q≠0):a3 q*d0 q^4=certNumer q:=by
  unfold a3 a2 a1 a0 certNumer
  field_simp [D0]
  ring

def Fnum(q:ℂ):ℂ:=
  410*(560*q^2-560*q+113)/3-
    5*(980*q^2-980*q+36587)*Aminus q^2/108+
    5*(1610*q^2-1610*q+263)*Aminus q^3/72+
    5*(18270*q^2-18270*q+7351)*Aminus q/3
def F(q:ℂ):ℂ:=Fnum q/Aminus q^4

def scaledTarget(q:ℂ):ℂ:=
  (Fnum (q+1)*Aminus q^4-Fnum q*Aplus q^4)*q^5+
    ((115/18)*q^2-10)*Aminus q^4*Aplus q^4
def scale(q:ℂ):ℂ:=q^5*Aminus q^4*Aplus q^4

set_option maxHeartbeats 1200000 in
theorem polynomial_certificate(q:ℂ):(9:ℂ)^4*certNumer q=q^11*scaledTarget q:=by
  unfold certNumer n0 n1 n2 n3 d0 d1 d2 d3 scaledTarget Fnum Aminus Aplus
  ring

theorem central_difference {q:ℂ}(Q:q≠0)(M:Aminus q≠0)(P:Aplus q≠0):
    a3 q=F (q+1)-F q+115/(18*q^3)-10/q^5:=by
  have D0:d0 q≠0:=by unfold d0;exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 Q) M) P) (by norm_num)
  have Sc:scale q≠0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 Q) (pow_ne_zero 4 M)) (pow_ne_zero 4 P)
  have B:a3 q*scale q=scaledTarget q:=by
    apply mul_left_cancel₀ (pow_ne_zero 11 Q)
    calc
      _=(9:ℂ)^4*certNumer q:=by rw [←a3_numerator D0];unfold scale d0;ring
      _=_:=polynomial_certificate q
  apply mul_right_cancel₀ Sc
  rw [B]
  unfold scale scaledTarget F
  rw [←A_shift]
  field_simp [Q,M,P] <;>ring

theorem physical_central_difference {q:ℝ}(H:0<q):
    a3 (q:ℂ)=F ((q:ℂ)+1)-F (q:ℂ)+115/(18*(q:ℂ)^3)-10/(q:ℂ)^5:=
  central_difference (by exact_mod_cast H.ne') (Aminus_real_ne q) (Aplus_real_ne q)

theorem residue_orientation(q:ℂ):I*(I*a3 q)= -a3 q:=by rw [←mul_assoc,I_mul_I,neg_one_mul]

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.polynomial_certificate
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.physical_central_difference
