import AdS5CFT4.Perturbative.TorusGSOModularT

/-! Actual Dedekind eta product under T, including its physical
vacuum phase rather than only the periodicity of eta^24. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GSO
open Complex Function

def EtaTphase:ℂ:=cexp ((Real.pi:ℂ)*I/12)

theorem eta_q_T(n:ℕ)(τ:ℂ):ModularForm.eta_q n (τ+1)=ModularForm.eta_q n τ:=by
  rw [ModularForm.eta_q_eq_pow,ModularForm.eta_q_eq_pow]
  have E:2*(Real.pi:ℂ)*I*(τ+1)=2*(Real.pi:ℂ)*I*τ+2*Real.pi*I:=by ring
  rw [E,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem eta_T(τ:ℂ):ModularForm.eta (τ+1)=EtaTphase*ModularForm.eta τ:=by
  unfold ModularForm.eta
  simp_rw [eta_q_T]
  unfold EtaTphase Periodic.qParam
  push_cast
  have E:2*(Real.pi:ℂ)*I*(τ+1)/24=(Real.pi:ℂ)*I/12+2*Real.pi*I*τ/24:=by ring
  rw [E,Complex.exp_add]
  ring

theorem etaTphase_twelve:EtaTphase^12 = -1:=by
  unfold EtaTphase
  rw [←Complex.exp_natCast_mul]
  convert Complex.exp_pi_mul_I using 1
  congr 1
  ring

#print axioms eta_T
#print axioms etaTphase_twelve
end AdS5CFT4.Perturbative.GSO
