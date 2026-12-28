import AdS5CFT4.Moduli.EqualSpinKerrHorizon
/-! Classical grand-canonical comparison of neutral equal-spin
MP-AdS5 with rotating thermal AdS. AMD energy and total angular
momentum are literature inputs (Dias–Horowitz–Santos eq. 2.23,
arXiv:1105.4167); energies are relative to empty AdS. Temperature
and area were independently derived from the true metric. This
compares these two saddle families, not all classical fillings,
finite-N phase transitions or dynamical stability. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualSpin
open Real Filter Set
open scoped Topology

theorem radialBolt_cont {L u w:ℝ}(up:0<u)(d:0<nonext u w):ContinuousAt (radialBolt L u w) 0:=by
  have q:quadratic u w (boltX u 0)≠0:=by
    unfold boltX
    norm_num
    rw [horizon_quadratic up d]
    exact (div_pos (by positivity) (cap_positive d)).ne'
  unfold radialBolt quadratic boltX
  unfold quadratic boltX at q
  fun_prop (disch:=exact q)
theorem timeBolt_cont {u w:ℝ}(up:0<u):ContinuousAt (timeBolt u w) 0:=by
  unfold timeBolt boltX
  fun_prop (disch:=simpa using up.ne')
theorem actual_positive_Rindler_limits {L u w:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w):
    Tendsto (radialBolt L u w) (𝓝[>]0) (𝓝 (L^2*cap u w/((1+u)*nonext u w))) ∧
    Tendsto (timeBolt u w) (𝓝[>]0) (𝓝 (nonext u w/u)):=by
  constructor
  · have h: Tendsto (radialBolt L u w) (𝓝[>]0) (𝓝 (radialBolt L u w 0)):=
      (radialBolt_cont up d).tendsto.mono_left nhdsWithin_le_nhds
    rw [radialBolt_zero lp up d] at h
    exact h
  · have h: Tendsto (timeBolt u w) (𝓝[>]0) (𝓝 (timeBolt u w 0)):=
      (timeBolt_cont up).tendsto.mono_left nhdsWithin_le_nhds
    rw [timeBolt_zero] at h
    exact h

def energyAMD(L G u w:ℝ):ℝ:=π*L^2/(8*G)*mass u w*(3+(spin u w)^2)
def momentumAMD(L G u w:ℝ):ℝ:=π*L^3/(8*G)*4*mass u w*spin u w
def Gibbs(L G u w:ℝ):ℝ:=energyAMD L G u w-(w/L)*momentumAMD L G u w-temperature L u w*entropy L G u w
theorem TS_actual {L G u w:ℝ}(lp:0<L)(gp:0<G)(up:0<u)(d:0<nonext u w):
    temperature L u w*entropy L G u w=
      π*L^2/(4*G)*u*((1+u)/cap u w)*nonext u w:=by
  rw [temperature_actual lp up d,entropy,horizon_area_actual lp up d]
  have h:0<(1+u)/cap u w:=div_pos (by positivity) (cap_positive d)
  field_simp [lp.ne',gp.ne',pi_ne_zero,(sqrt_pos.2 up).ne']
  exact sq_sqrt h.le
theorem Gibbs_actual {L G u w:ℝ}(lp:0<L)(gp:0<G)(up:0<u)(d:0<nonext u w):
    Gibbs L G u w=π*L^2/(8*G)*u*(1-u^2*(1-w^2))/cap u w:=by
  unfold Gibbs
  rw [TS_actual lp gp up d]
  unfold energyAMD momentumAMD mass spin
  field_simp [lp.ne',gp.ne',cap_nonzero d,show 1+u≠0 by positivity]
  unfold nonext
  ring

theorem Gibbs_sign {L G u w:ℝ}(lp:0<L)(gp:0<G)(up:0<u)(d:0<nonext u w):
    (Gibbs L G u w<0 ↔ 1<u^2*(1-w^2)) ∧
    (Gibbs L G u w=0 ↔ u^2*(1-w^2)=1) :=by
  rw [Gibbs_actual lp gp up d]
  have p:0<π*L^2/(8*G)*u:=by positivity
  have c:=cap_positive d
  constructor
  · rw [div_lt_iff₀ c,zero_mul,mul_neg_iff];simp [p,not_lt_of_ge p.le,sub_neg]
  · rw [div_eq_zero_iff]
    simp only [c.ne',or_false,mul_eq_zero,p.ne',false_or]
    constructor <;>intro h <;>linarith

theorem subcritical_HP_temperature {L G u w:ℝ}(lp:0<L)(gp:0<G)(up:0<u)(hw:w^2<1)
    (transition:Gibbs L G u w=0):
    temperature L u w=(1+2*sqrt (1-w^2))/(2*π*L):=by
  have b:0<1-w^2:=sub_pos.mpr hw
  have d:0<nonext u w:=by unfold nonext;positivity
  have eq:=((Gibbs_sign lp gp up d).2.mp transition)
  have s:0<sqrt (1-w^2):=sqrt_pos.2 b
  have h:(u*sqrt (1-w^2))^2=1:=by rw [mul_pow,sq_sqrt b.le,eq]
  have h':u*sqrt (1-w^2)=1:=by nlinarith [mul_pos up s]
  have H:(1+u)/cap u w=u:=by
    unfold cap
    field_simp [show 1+u*(1-w^2)≠0 by positivity]
    nlinarith
  have D:nonext u w=1+2*sqrt (1-w^2):=by
    unfold nonext
    have e:=congrArg (fun z:ℝ=>z*sqrt (1-w^2)) h'
    rw [mul_assoc,←pow_two,sq_sqrt b.le,one_mul] at e
    linarith
  rw [temperature_actual lp up d,H,D]
  field_simp [(sqrt_pos.2 up).ne',lp.ne',pi_ne_zero]

#print axioms actual_positive_Rindler_limits
#print axioms Gibbs_actual
#print axioms Gibbs_sign
#print axioms subcritical_HP_temperature
end AdS5CFT4.Moduli.EqualSpin
