import AdS5CFT4.Gauge.TwistedMagneticField
import AdS5CFT4.Gauge.TwistedMagneticAnomaly
/-! Local spin/gauge cancellation for the actual source convention.
This is the covariant derivative on the preserved spin–R line; global
bundle trivialization/spin structure and the index theorem remain
inputs. 3 independent physical Cartan rotations, not the diagonal
canonical Maxwell charge. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic
open Real
open AdS5CFT4.Protected.Cartan
open scoped BigOperators

def source (L y:ℝ)(a:Three)(i:P):ThreeR:=fun p=>gauge L (a p) y (.inr i)/L
theorem actual_source {L:ℝ}(hL:0<L)(y:ℝ)(a:Three)(i:P):
    source L y a i=fun j=>a j*omega y i:=by
  funext j
  unfold source gauge
  field_simp [hL.ne'] <;>ring

def spinCoefficient (L y:ℝ)(a:Three)(s:ℝ)(i:P)(w:Fin 4):ℝ:=
    s*omega y i-weights (source L y a i) w

theorem actual_spin_coefficient {L:ℝ}(hL:0<L)(y:ℝ)(a:Three)(s:ℝ)(i:P)(w:Fin 4):
    spinCoefficient L y a s i w=(s-weights a w)*omega y i:=by
  rw [spinCoefficient,actual_source hL]
  fin_cases w <;>simp [weights] <;>ring

theorem local_twist {L y:ℝ}(hL:0<L)(hy:0<y)(a:Three):
    (∀i:P,spinCoefficient L y a (1/2) i 0=0) ↔
      a 0+a 1+a 2=1:=by
  simp_rw [actual_spin_coefficient hL]
  constructor
  · intro H
    have E:=H 0
    have f:= (mul_eq_zero.mp E).resolve_right (by simp [omega,hy.ne'])
    exact (Anomaly.supercharge_twist a).mp (by linarith)
  · intro H i
    rw [(Anomaly.supercharge_twist a).mpr H,sub_self,zero_mul]

def dChargedConst (L y:ℝ)(a:Three)(i:P)(w:Fin 4)(s:ℝ)(ψ:ℂ):ℂ:=
    Complex.I*(spinCoefficient L y a s i w:ℝ)*ψ

theorem parallel_constant {L y:ℝ}(hL:0<L)(hy:0<y)(a:Three)
    (ha:a 0+a 1+a 2=1)(ψ:ℂ)(i:P):
    dChargedConst L y a i 0 (1/2) ψ=0:=by
  unfold dChargedConst
  rw [(local_twist hL hy a).mpr ha i]
  simp

#print axioms actual_source
#print axioms actual_spin_coefficient
#print axioms local_twist
#print axioms parallel_constant
end AdS5CFT4.Gauge.TwistedMagnetic
