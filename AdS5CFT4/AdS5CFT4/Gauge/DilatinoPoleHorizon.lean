import AdS5CFT4.Gauge.DilatinoPolePolar
/-! First fermionic Matsubara horizon degeneracy, independently
derived using the true regular-frame first-order Dirac equation.
At the special momentum the second row loses every horizon
constraint. Its vanishing factor cancels explicitly in the
exterior, producing a completely regular first-order system. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatinoPole
open Complex
open AdS5CFT4.Moduli.Black (lapse lapseD)
def specialFreq(L H:ℝ):ℂ:= -I*(H:ℂ)/(L:ℂ)^2
def specialMomentum(L H m:ℝ)(e:ℂ):ℂ:=I*e*(m:ℂ)*(H:ℂ)/(L:ℂ)
theorem true_horizon_lapse {L H:ℝ}(hl:0<L)(hh:0<H):
    lapse L H H=0 ∧ lapseD L H H=4*H/L^2:=by
  unfold lapse lapseD
  constructor <;>field_simp [hh.ne',hl.ne'] <;>ring
theorem actual_horizon_obstruction {L H:ℝ}(hl:0<L)(hh:0<H)
    (m:ℝ)(ω k e p q dp:ℂ):
    rowM L (lapse L H H) H (lapseD L H H) m ω k e p q dp=
      (2*(H:ℂ)/(L:ℂ)^2-2*I*ω)*p+
       (-I*e*k*(L:ℂ)/(H:ℂ)-(m:ℂ))*q:=by
  obtain ⟨F,D⟩:=true_horizon_lapse hl hh
  unfold rowM
  rw [F,D]
  push_cast
  ring
theorem both_free_iff {L H:ℝ}(hl:0<L)(hh:0<H)
    (m:ℝ)(ω k e:ℂ)(he:e^2=1):
    (∀p q dp,rowM L (lapse L H H) H (lapseD L H H) m ω k e p q dp=0)↔
      ω=specialFreq L H ∧ k=specialMomentum L H m e:=by
  simp_rw [actual_horizon_obstruction hl hh]
  have l0:(L:ℂ)≠0:=ofReal_ne_zero.mpr hl.ne'
  have h0:(H:ℂ)≠0:=ofReal_ne_zero.mpr hh.ne'
  have e0:e≠0:=by intro E;rw [E,zero_pow (by decide:2≠0)] at he;exact zero_ne_one he
  unfold specialFreq specialMomentum
  constructor
  · intro h
    have A:=h 1 0 0
    have B:=h 0 1 0
    simp at A B
    constructor
    · calc ω=-(I*(I*ω)):=by rw [←mul_assoc,I_mul_I,neg_one_mul,neg_neg]
           _= -I*(H:ℂ)/(L:ℂ)^2:=by
             rw [show I*ω=(H:ℂ)/(L:ℂ)^2 by linear_combination -A/2]
             ring
    · have C:I*e*k= -(m:ℂ)*(H:ℂ)/(L:ℂ):=by
        field_simp [l0,h0] at B ⊢
        linear_combination -B
      calc k= -(I*e*(I*e*k)):=by
              rw [show I*e*(I*e*k)=(I*I)*e^2*k by ring,I_mul_I,he]
              ring
           _= I*e*(m:ℂ)*(H:ℂ)/(L:ℂ):=by rw [C];ring
  · rintro ⟨rfl,rfl⟩ p q dp
    rw [show 2*(H:ℂ)/(L:ℂ)^2-2*I*(-I*(H:ℂ)/(L:ℂ)^2)=0 by rw [show 2*I*(-I*(H:ℂ)/(L:ℂ)^2)= -2*(I*I)*(H:ℂ)/(L:ℂ)^2 by ring,I_mul_I];ring]
    have E:-I*e*(I*e*(m:ℂ)*(H:ℂ)/(L:ℂ))*(L:ℂ)/(H:ℂ)-(m:ℂ)=0:=by
      field_simp [l0,h0]
      rw [I_sq,he]
      ring
    rw [E];ring

def commonFactor(L H r:ℝ):ℝ:=(r+H)*(r^2+H^2)/(L^2*r^2)
def pCoeff(L H r:ℝ):ℝ:=(r^3-H*r^2-H^2*r-H^3)/(L^2*r^3)
def qCoeff(H r m:ℝ):ℝ:= -m/r
theorem actual_factorization {L H r:ℝ}(hl:0<L)(hr:0<r):
    lapse L H r=(r-H)*commonFactor L H r ∧
    lapseD L H r/2-2*H/L^2=(r-H)*pCoeff L H r:=by
  unfold lapse lapseD commonFactor pCoeff
  constructor <;>field_simp [hl.ne',hr.ne'] <;>ring
theorem factor_positive {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:0<r):
    0<commonFactor L H r:=by unfold commonFactor;positivity

theorem actual_special_rows {L H r:ℝ}(hl:0<L)(hr:0<r)(m:ℝ)
    {e:ℂ}(he:e^2=1)(p q dp dq:ℂ):
    rowP L r m (specialMomentum L H m e) e p dq=
      dq+(-((m:ℂ)*(H:ℂ)/(r:ℂ))-(m:ℂ))*p ∧
    rowM L (lapse L H r) r (lapseD L H r) m (specialFreq L H)
      (specialMomentum L H m e) e p q dp=
      ((r-H:ℝ):ℂ)*((commonFactor L H r:ℂ)*dp+(pCoeff L H r:ℂ)*p+
        (qCoeff H r m:ℂ)*q):=by
  have l0:(L:ℂ)≠0:=ofReal_ne_zero.mpr hl.ne'
  have r0:(r:ℂ)≠0:=ofReal_ne_zero.mpr hr.ne'
  obtain ⟨F,D⟩:=actual_factorization (H:=H) hl hr
  have K:I*e*specialMomentum L H m e*(L:ℂ)/(r:ℂ)= -(m:ℂ)*(H:ℂ)/(r:ℂ):=by
    unfold specialMomentum
    field_simp [l0,r0]
    rw [I_sq,he]
    ring
  have W:(lapseD L H r:ℂ)/2-2*I*specialFreq L H=
      ((r-H:ℝ):ℂ)*(pCoeff L H r:ℂ):=by
    unfold specialFreq
    rw [show 2*I*(-I*(H:ℂ)/(L:ℂ)^2)= -2*(I*I)*(H:ℂ)/(L:ℂ)^2 by ring,I_mul_I]
    push_cast
    exact_mod_cast D
  constructor
  · unfold rowP
    rw [K]
    ring
  · unfold rowM
    rw [F,W,show -I*e*specialMomentum L H m e*(L:ℂ)/(r:ℂ)= - (I*e*specialMomentum L H m e*(L:ℂ)/(r:ℂ)) by ring,K]
    push_cast
    unfold qCoeff
    push_cast
    field_simp [r0]
    ring

def pRHS(L H r m:ℝ)(p q:ℂ):ℂ:=
    -((pCoeff L H r:ℂ)*p+(qCoeff H r m:ℂ)*q)/(commonFactor L H r:ℂ)
def qRHS(H r m:ℝ)(p:ℂ):ℂ:=((m:ℂ)*(H:ℂ)/(r:ℂ)+(m:ℂ))*p
theorem actual_regular_iff {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:0<r)(hne:r≠H)
    (m:ℝ){e:ℂ}(he:e^2=1)(p q dp dq:ℂ):
    (rowP L r m (specialMomentum L H m e) e p dq=0 ∧
      rowM L (lapse L H r) r (lapseD L H r) m (specialFreq L H)
        (specialMomentum L H m e) e p q dp=0)↔
      dp=pRHS L H r m p q ∧ dq=qRHS H r m p:=by
  obtain ⟨A,B⟩:=actual_special_rows hl hr m he p q dp dq
  have hF:(commonFactor L H r:ℂ)≠0:=ofReal_ne_zero.mpr (factor_positive hl hh hr).ne'
  have hR:((r-H:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
  rw [A,B,mul_eq_zero]
  simp only [hR,false_or]
  unfold pRHS qRHS
  constructor
  · rintro ⟨E,W⟩
    constructor
    · apply (eq_div_iff hF).mpr
      linear_combination W
    · linear_combination E
  · rintro ⟨E,W⟩
    rw [E,W]
    constructor
    · ring
    · field_simp [hF] <;>ring
theorem actual_finite_horizon_jet {L H:ℝ}(hl:0<L)(hh:0<H)(m:ℝ)(p q:ℂ):
    pRHS L H H m p q=p/(2*(H:ℂ))+(m:ℂ)*(L:ℂ)^2*q/(4*(H:ℂ)^2) ∧
    qRHS H H m p=2*(m:ℂ)*p:=by
  have l0:(L:ℂ)≠0:=ofReal_ne_zero.mpr hl.ne'
  have h0:(H:ℂ)≠0:=ofReal_ne_zero.mpr hh.ne'
  unfold pRHS qRHS commonFactor pCoeff qCoeff
  push_cast
  constructor <;>field_simp [l0,h0] <;>ring
#print axioms actual_finite_horizon_jet
#print axioms both_free_iff
#print axioms actual_special_rows
#print axioms actual_regular_iff
end AdS5CFT4.Gauge.DilatinoPole
