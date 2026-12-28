import AdS5CFT4.Gauge.STUCharged20Tangent
import AdS5CFT4.Gauge.STUHelicalBFOriginal
/-! The potential instability of charged scalar 20′ modes is
a DIFFERENT sector from the already bounded vector helicity
matrix. Compute the dimensionless static mass from the genuine
unit-charge gauge connection and independently measured
AdS2 radius, for all three unequal regular extremal charges. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCharged20
open Real Finset AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.STURCurrentIR
open AdS5CFT4.Gauge.STUHelicalBF (Xphys Ephys unitE timeShare pairShare X_positive
  pairShare_actual timeShare_positive timeShare_sum pairShare_positive electric_share radius R_positive E_binding)
open scoped BigOperators

def effective(Q:Charge)(h:ℝ)(i:Fin 3):ℝ:=
  radius2 Q h*mass2 (Xphys Q h) i-4*(radius2 Q h*Ephys Q h i)^2

theorem metric_scalar_product {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i j:Fin 3):
    radius2 Q h*Xphys Q h i*Xphys Q h j=
      timeShare Q h i*timeShare Q h j/(4*pairShare Q h):=by
  have A:rootP Q h^6=P Q h:=root_six hp qp
  have D:d2 Q h=4*h^2*bsum Q h:=by unfold d2 dHat bsum B totalQ;ring
  have Bp(i:Fin 3):0<B Q h i:=Bpos hp qp i
  have SB:0<bsum Q h:=by unfold bsum;positivity [Bp 0,Bp 1,Bp 2]
  rw [pairShare_actual hp qp]
  unfold radius2 cEF f2 Xphys timeShare
  rw [D,←A]
  field_simp [hp.ne',(root_pos Q h).ne',(Bp i).ne',(Bp j).ne',SB.ne'] <;>ring

theorem true_mass_term {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h)(i:Fin 3):
    radius2 Q h*mass2 (Xphys Q h) i=
       timeShare Q h i*(2*timeShare Q h i-1)/pairShare Q h:=by
  have A:=metric_scalar_product hp qp i i
  have A0:=metric_scalar_product hp qp i 0
  have A1:=metric_scalar_product hp qp i 1
  have A2:=metric_scalar_product hp qp i 2
  have H:=timeShare_sum hp qp ext
  have S:=pairShare_positive hp qp
  unfold mass2 sumX
  calc
    _=4*(2*(radius2 Q h*Xphys Q h i*Xphys Q h i)-
        (radius2 Q h*Xphys Q h i*Xphys Q h 0+radius2 Q h*Xphys Q h i*Xphys Q h 1+
          radius2 Q h*Xphys Q h i*Xphys Q h 2)):=by ring
    _=_:=by rw [A,A0,A1,A2];field_simp [S.ne'];linear_combination -timeShare Q h i*H

theorem true_electric_term {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    4*(radius2 Q h*Ephys Q h i)^2=
      (timeShare Q h i)^2*(unitE Q h i)^2/pairShare Q h:=by
  have H:radius Q h^2=radius2 Q h:=sq_sqrt (radius_positive hp qp).le
  have R:=R_positive hp qp
  have X:=metric_scalar_product hp qp i i
  have S:=pairShare_positive hp qp
  rw [E_binding hp qp i,←H]
  calc
    _=4*(radius Q h^2*Xphys Q h i*Xphys Q h i)*(unitE Q h i)^2:=by
      field_simp [R.ne'] <;>ring
    _=_:=by rw [H,X];field_simp [S.ne'] <;>ring

theorem actual_effective_mass {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h)(i:Fin 3):
    effective Q h i=
      timeShare Q h i*(2*timeShare Q h i-1)/pairShare Q h-
      timeShare Q h i^3*(1-timeShare Q h i)/pairShare Q h^2:=by
  unfold effective
  rw [true_mass_term hp qp ext i,true_electric_term hp qp i,electric_share hp qp ext i]
  field_simp [(pairShare_positive hp qp).ne'] <;>ring

def shareMass(ta tb tc:ℝ):ℝ:=
  ta*(2*ta-1)/(ta*tb+ta*tc+tb*tc)-ta^3*(1-ta)/(ta*tb+ta*tc+tb*tc)^2

theorem exact_BF_identity {ta tb tc:ℝ}(A:0<ta)(B:0<tb)(C:0<tc)
    (sum:ta+tb+tc=1):
    shareMass ta tb tc+1/2= -(ta^2*tb^2+ta^2*tc^2-tb^2*tc^2)/(2*(ta*tb+ta*tc+tb*tc)^2):=by
  have P:0<ta*tb+ta*tc+tb*tc:=by positivity
  unfold shareMass
  field_simp [P.ne']
  linear_combination 2*ta*(ta+tb)*(ta+tc)*sum

theorem shareMass_strict {ta tb tc:ℝ}(A:0<ta)(B:0<tb)(C:0<tc)
    (sum:ta+tb+tc=1)(ord:tb≤ta):shareMass ta tb tc< -1/2:=by
  have I:=exact_BF_identity A B C sum
  have P:0<ta*tb+ta*tc+tb*tc:=by positivity
  have M:0≤ta^2-tb^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr ord) (show 0≤ta+tb by positivity)]
  have G:0<ta^2*tb^2+ta^2*tc^2-tb^2*tc^2:=by
    rw [show ta^2*tb^2+ta^2*tc^2-tb^2*tc^2=ta^2*tb^2+(ta^2-tb^2)*tc^2 by ring]
    exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg M (sq_nonneg _))
  have N:0< (ta^2*tb^2+ta^2*tc^2-tb^2*tc^2)/(2*(ta*tb+ta*tc+tb*tc)^2):=by positivity
  rw [neg_div] at I
  linarith

theorem strict_if_companion {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h)
    (i j:Fin 3)(ne:i≠j)(ord:timeShare Q h j≤timeShare Q h i):
    effective Q h i< -1/2:=by
  let t:=timeShare Q h
  have T(i:Fin 3):0<t i:=timeShare_positive hp qp i
  have S:t 0+t 1+t 2=1:=timeShare_sum hp qp ext
  have Coe(i:Fin 3):effective Q h i=t i*(2*t i-1)/(t 0*t 1+t 0*t 2+t 1*t 2)-
      t i^3*(1-t i)/(t 0*t 1+t 0*t 2+t 1*t 2)^2:=actual_effective_mass hp qp ext i
  have O:t j≤t i:=ord
  rw [Coe i]
  fin_cases i <;>fin_cases j
  all_goals try contradiction
  · change t 1≤t 0 at O
    change t 0*(2*t 0-1)/(t 0*t 1+t 0*t 2+t 1*t 2)-
      t 0^3*(1-t 0)/(t 0*t 1+t 0*t 2+t 1*t 2)^2 < -1/2
    have A:=shareMass_strict (T 0) (T 1) (T 2) (by linarith:t 0+t 1+t 2=1) O
    unfold shareMass at A
    convert A using 1 <;>ring
  · change t 2≤t 0 at O
    change t 0*(2*t 0-1)/(t 0*t 1+t 0*t 2+t 1*t 2)-
      t 0^3*(1-t 0)/(t 0*t 1+t 0*t 2+t 1*t 2)^2 < -1/2
    have A:=shareMass_strict (T 0) (T 2) (T 1) (by linarith:t 0+t 2+t 1=1) O
    unfold shareMass at A
    convert A using 1 <;>ring
  · change t 0≤t 1 at O
    change t 1*(2*t 1-1)/(t 0*t 1+t 0*t 2+t 1*t 2)-
      t 1^3*(1-t 1)/(t 0*t 1+t 0*t 2+t 1*t 2)^2 < -1/2
    have A:=shareMass_strict (T 1) (T 0) (T 2) (by linarith:t 1+t 0+t 2=1) O
    unfold shareMass at A
    convert A using 1 <;>ring
  · change t 2≤t 1 at O
    change t 1*(2*t 1-1)/(t 0*t 1+t 0*t 2+t 1*t 2)-
      t 1^3*(1-t 1)/(t 0*t 1+t 0*t 2+t 1*t 2)^2 < -1/2
    have A:=shareMass_strict (T 1) (T 2) (T 0) (by linarith:t 1+t 2+t 0=1) O
    unfold shareMass at A
    convert A using 1 <;>ring
  · change t 0≤t 2 at O
    change t 2*(2*t 2-1)/(t 0*t 1+t 0*t 2+t 1*t 2)-
      t 2^3*(1-t 2)/(t 0*t 1+t 0*t 2+t 1*t 2)^2 < -1/2
    have A:=shareMass_strict (T 2) (T 0) (T 1) (by linarith:t 2+t 0+t 1=1) O
    unfold shareMass at A
    convert A using 1 <;>ring
  · change t 1≤t 2 at O
    change t 2*(2*t 2-1)/(t 0*t 1+t 0*t 2+t 1*t 2)-
      t 2^3*(1-t 2)/(t 0*t 1+t 0*t 2+t 1*t 2)^2 < -1/2
    have A:=shareMass_strict (T 2) (T 1) (T 0) (by linarith:t 2+t 1+t 0=1) O
    unfold shareMass at A
    convert A using 1 <;>ring

theorem two_scalar_planes_BF {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h):
    ∃i j:Fin 3,i≠j∧effective Q h i< -1/2∧effective Q h j< -1/2:=by
  let t:=timeShare Q h
  have P(i j:Fin 3)(n:i≠j)(H:t j≤t i):effective Q h i< -1/2:=
    strict_if_companion hp qp ext i j n H
  rcases le_total (t 0) (t 1) with h01|h10
  · rcases le_total (t 0) (t 2) with h02|h20
    · exact ⟨1,2,by decide,P 1 0 (by decide) h01,P 2 0 (by decide) h02⟩
    · exact ⟨0,1,by decide,P 0 2 (by decide) h20,P 1 2 (by decide) (h20.trans h01)⟩
  · rcases le_total (t 1) (t 2) with h12|h21
    · exact ⟨0,2,by decide,P 0 1 (by decide) h10,P 2 1 (by decide) h12⟩
    · exact ⟨0,1,by decide,P 0 2 (by decide) (h21.trans h10),P 1 2 (by decide) h21⟩

theorem equal_share_mass:shareMass (1/3) (1/3) (1/3)= -5/9:=by norm_num [shareMass]

#print axioms actual_effective_mass
#print axioms exact_BF_identity
#print axioms two_scalar_planes_BF
end AdS5CFT4.Gauge.STUCharged20
