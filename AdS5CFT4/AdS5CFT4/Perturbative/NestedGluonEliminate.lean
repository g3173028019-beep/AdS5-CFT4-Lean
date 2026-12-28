import AdS5CFT4.Perturbative.NestedGluonAuxiliary

/-! Actual nested gluon positive-half Fourier equation reduction.
The physical input is original Eq4.30 and Eq4.32; we prove
the effective Eq4.34 with the extra Kn term by genuine
integrability and Fubini, and both occupations at t=0. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NestedGluon
open Real MeasureTheory Set BES BES.Cusp AF

def mainRow(g:ℝ)(ρ η:ℝ→ℝ)(t:ℝ):ℝ:=
  exp t*ρ t-ρ t+η t+4*g^2*t*(Kact (Kmain g) ρ t+Kact (Kd g) ρ t)-
    4*g^2*t*Kact (K1 g) η t

def effectiveDrive(g:ℝ)(ρ:ℝ→ℝ)(t:ℝ):ℝ:=
  bessel0 (g*t)+4*g^2*t*(fermi t*Kact (K0 g) ρ t+
    Kact (K1 g) (fun s=>fermi s*ρ s) t-
    Kact (Kmain g) ρ t-Kact (Kd g) ρ t-Kact (Kn g) ρ t)

def effectiveWeight(t:ℝ):ℝ:=exp (-2*t)*(1+exp t)

theorem effective_weight_nonzero(t:ℝ):effectiveWeight t≠0:=by unfold effectiveWeight;positivity

theorem effective_prefactor(t:ℝ):(exp t-1+fermi t)*effectiveWeight t=1:=by
  unfold effectiveWeight fermi
  rw [show -2*t= -(t+t) by ring,exp_neg,exp_add]
  field_simp [(exp_pos t).ne',show exp t+1≠0 by positivity]
  <;> ring

theorem exact_eliminated_row(g t:ℝ){ρ:ℝ→ℝ}(C:Continuous ρ)(R:IntegrableOn ρ (Ioi 0)):
    mainRow g ρ (auxiliary g ρ) t=
      (exp t-1+fermi t)*ρ t+bessel0 (g*t)-effectiveDrive g ρ t:=by
  unfold mainRow
  rw [auxiliary_return g t C R]
  unfold auxiliary effectiveDrive
  ring

theorem actual_effective_iff(g t:ℝ){ρ:ℝ→ℝ}(C:Continuous ρ)(R:IntegrableOn ρ (Ioi 0)):
    bessel0 (g*t)=mainRow g ρ (auxiliary g ρ) t ↔
      ρ t=effectiveWeight t*effectiveDrive g ρ t:=by
  rw [exact_eliminated_row g t C R]
  constructor
  · intro H
    have J:(exp t-1+fermi t)*ρ t=effectiveDrive g ρ t:=by linarith
    calc ρ t=(exp t-1+fermi t)*effectiveWeight t*ρ t:=by rw [effective_prefactor,one_mul]
         _=effectiveWeight t*((exp t-1+fermi t)*ρ t):=by ring
         _=_:=by rw [J]
  · intro H
    rw [H]
    have J:(exp t-1+fermi t)*(effectiveWeight t*effectiveDrive g ρ t)=effectiveDrive g ρ t:=by
      rw [←mul_assoc,effective_prefactor,one_mul]
    rw [J]
    ring

theorem actual_nested_occupations(g:ℝ){ρ:ℝ→ℝ}(H:bessel0 (g*0)=mainRow g ρ (auxiliary g ρ) 0):
    ρ 0=2 ∧ auxiliary g ρ 0=1:=by
  simp [mainRow,bessel0_zero] at H
  have E:auxiliary g ρ 0=ρ 0/2:=by simp [auxiliary,fermi];ring
  rw [E] at H
  constructor
  · linarith
  · rw [E]
    linarith

theorem zero_coupling_density{ρ:ℝ→ℝ}(C:Continuous ρ)(R:IntegrableOn ρ (Ioi 0))
    (H:∀ t:ℝ,t∈Ioi (0:ℝ)→bessel0 (0*t)=mainRow 0 ρ (auxiliary 0 ρ) t):
    ∀ t:ℝ,t∈Ioi (0:ℝ)→ρ t=exp (-t)+exp (-2*t):=by
  intro t T
  have E:=(actual_effective_iff 0 t C R).mp (H t T)
  unfold effectiveWeight effectiveDrive at E
  simp [bessel0_zero] at E
  rw [E,mul_add,mul_one]
  rw [←exp_add,show -(2*t)+t= -t by ring,show -(2*t)=-2*t by ring]
  ring

theorem actual_gluon_one_loop{ρ:ℝ→ℝ}(C:Continuous ρ)(R:IntegrableOn ρ (Ioi 0))
    (H:∀ t:ℝ,t∈Ioi (0:ℝ)→bessel0 (0*t)=mainRow 0 ρ (auxiliary 0 ρ) t):
    2*(∫ t in Ioi (0:ℝ),ρ t)=3:=by
  have A:(∫ t in Ioi (0:ℝ),ρ t)=(∫ t in Ioi (0:ℝ),exp (-t)+exp (-2*t)):=
    setIntegral_congr_fun measurableSet_Ioi (zero_coupling_density C R H)
  have B:IntegrableOn (fun t:ℝ=>exp (-t)) (Ioi 0):=by simpa only [pow_zero,one_mul] using Octagon.expMoment_L1 0
  have J:(∫ t in Ioi (0:ℝ),exp (-t))=1:=by simpa only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one] using Octagon.expMoment 0
  have E:(∫ t in Ioi (0:ℝ),exp (-2*t))=1/2:=by
    have F:=integral_comp_mul_left_Ioi (fun t:ℝ=>exp (-t)) 0 (by norm_num:0<(2:ℝ))
    simp only [mul_zero,smul_eq_mul] at F
    rw [←show (∫t in Ioi (0:ℝ),exp (-(2*t)))=∫t in Ioi (0:ℝ),exp (-2*t) by congr 1;funext t;congr 1;ring]
    rw [F,J]
    norm_num
  have D:IntegrableOn (fun t:ℝ=>exp (-2*t)) (Ioi 0):=
    Integrable.of_integral_ne_zero (by rw [E];norm_num)
  rw [A,integral_add B D,J,E]
  norm_num

#print axioms actual_effective_iff
#print axioms actual_nested_occupations
#print axioms actual_gluon_one_loop
end AdS5CFT4.Perturbative.NestedGluon
