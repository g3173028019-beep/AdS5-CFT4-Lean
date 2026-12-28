import AdS5CFT4.Moduli.D3Transmission

/-! The probability is physical horizon flux per incident flux:
the Kelvin-transformed solution has incoming unit current in the
throat. Its decomposition against unit-flux flat ingoing and outgoing
waves obeys exact flux conservation, at every positive frequency. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Outer
open Complex Real Set Filter
open scoped Topology
def hor(a x:ℝ):ℂ:=kelvin a (field a) x
def horP(a x:ℝ):ℂ:=kSlope a x (field a (invRad a x)) (slope a (invRad a x))
theorem ingoing_current {a x:ℝ}(ha:0<a)(hx:0<x):
    W x (star (hor a x)) (star (horP a x)) (hor a x) (horP a x)= -2*I :=by
  have pos : 0 < invRad a x:=by unfold invRad;positivity
  have v:=wronskian_inversion (a:=a) (x:=x) ha hx
    (star (field a (invRad a x))) (star (slope a (invRad a x))) (field a (invRad a x)) (slope a (invRad a x))
  rw [absolute_current a pos] at v
  simpa [hor,horP,kelvin,amp,kSlope,Complex.star_def,neg_mul,mul_comm] using v

def incoming(a:ℝ):ℂ:=connection a (field a a) (slope a a)
def outgoingCoeff(a:ℝ):ℂ:=W a (star (field a a)) (star (slope a a)) (hor a a) (horP a a)/(2*I)
theorem decomposes {a:ℝ}(ha:0<a):
    hor a a=incoming a*star (field a a)+outgoingCoeff a*field a a ∧
    horP a a=incoming a*star (slope a a)+outgoingCoeff a*slope a a :=by
  have x:invRad a a=a:=by unfold invRad;field_simp
  have w:=absolute_current a ha
  have Ac:incoming a=W a (hor a a) (horP a a) (field a a) (slope a a)/(2*I):=by simp [incoming,connection,hor,horP,kelvin,x]
  rw [Ac,outgoingCoeff];unfold W at *
  constructor <;>field_simp
  · linear_combination (norm:=ring_nf) -(hor a a)*w
  · linear_combination (norm:=ring_nf) -(horP a a)*w

theorem scattering_unitary {a:ℝ}(ha:0<a):‖incoming a‖^2-‖outgoingCoeff a‖^2=1 :=by
  obtain ⟨e,s⟩:=decomposes ha
  have oh:=ingoing_current ha ha
  have raw:=absolute_current a ha
  let A:=incoming a;let B:=outgoingCoeff a
  have rev:(star A*A:ℂ)=((‖A‖:ℂ))^2:=by
    rw [mul_comm];exact Complex.mul_conj' _
  have pos:(star B*B:ℂ)=((‖B‖:ℂ))^2:=by
    rw [mul_comm];exact Complex.mul_conj' _
  have expr: W a (star (hor a a)) (star (horP a a)) (hor a a) (horP a a)=
      (star B*B-star A*A)*W a (star (field a a)) (star (slope a a)) (field a a) (slope a a) :=by
    rw [e,s];unfold W;dsimp only [A,B];simp [star_mul'];ring
  rw [oh,raw,rev,pos] at expr
  have ep : ((‖A‖:ℂ))^2-((‖B‖:ℂ))^2=1:=by
    apply mul_left_cancel₀ (show 2*I≠0 by simp)
    linear_combination (norm:=ring_nf) expr
  exact_mod_cast ep
theorem probability_range {a:ℝ}(ha:0<a):0<prob a ∧ prob a≤1:=by
  have e:=scattering_unitary ha
  have h:1≤‖incoming a‖^2:=by linarith [sq_nonneg ‖outgoingCoeff a‖]
  change 0<1/‖incoming a‖^2 ∧ 1/‖incoming a‖^2≤1
  constructor
  · exact one_div_pos.mpr (by linarith)
  · exact (div_le_one (by linarith)).mpr h
#print axioms scattering_unitary
end AdS5CFT4.Moduli.Absorb.Outer
