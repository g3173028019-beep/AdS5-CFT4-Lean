import AdS5CFT4.Localization.TorusReduction
import AdS5CFT4.Localization.CircleWilsonHolonomy
/-! Both arbitrary-flat-metric torus coordinates have coordinate
period 1. Their two Wilson holonomies identify exactly two independent
integer 2π shifts. Explicit smooth U(1) winding gauge transformations
realize every such shift, irrespective of torus shape. -/
open Real Complex
noncomputable section
namespace AdS5CFT4.Localization.TorusReduction
open CircleWilsonHolonomy
abbrev Z2:=Fin 2→ℤ

def angleHolonomy(v:V2):Fin 2→ℂ:=fun i↦holonomy 1 (v i)
def angleShift(n:Z2):V2:=fun i↦2*Real.pi*(n i:ℝ)

theorem actual_angle(v:V2)(i:Fin 2):angleHolonomy v i=phase (v i):=by
  simp [angleHolonomy,actual_holonomy]

theorem joint_exact_period(u v:V2):
    angleHolonomy u=angleHolonomy v↔∃n:Z2,∀i,u i=v i+angleShift n i:=by
  constructor
  · intro H
    have E(i:Fin 2):∃n:ℤ,u i=v i+2*Real.pi*n:=by
      have A:=congrFun H i
      rw [actual_angle,actual_angle] at A
      exact (phase_equal _ _).mp A
    choose n N using E
    exact ⟨n,N⟩
  · rintro ⟨n,N⟩
    funext i
    rw [actual_angle,actual_angle,N i]
    exact (phase_equal _ _).mpr ⟨n i,rfl⟩

def windingGauge(n:Z2)(s:V2):ℂ:=phase (angleShift n 0*s 0+angleShift n 1*s 1)
theorem coordinate_gauge_period(n:Z2)(s:V2)(i:Fin 2):
    windingGauge n (fun j↦s j+if j=i then 1 else 0)=windingGauge n s:=by
  unfold windingGauge
  rw [show angleShift n 0*(s 0+if (0:Fin 2)=i then 1 else 0)+
      angleShift n 1*(s 1+if (1:Fin 2)=i then 1 else 0)=
      angleShift n 0*s 0+angleShift n 1*s 1+angleShift n i by
        fin_cases i <;>simp <;> ring,phase_add]
  have P:phase (angleShift n i)=1:=phase_period (n i)
  rw [P,mul_one]

def gaugeAlong(n:Z2)(s:V2)(i:Fin 2)(u:ℝ):ℂ:=
  windingGauge n (Function.update s i u)

theorem gaugeAlong_deriv(n:Z2)(s:V2)(i:Fin 2)(u:ℝ):
    HasDerivAt (gaugeAlong n s i)
      (Complex.I*(angleShift n i:ℂ)*gaugeAlong n s i u) u:=by
  have D:HasDerivAt
      (fun x:ℝ↦angleShift n 0*(Function.update s i x) 0+angleShift n 1*(Function.update s i x) 1)
      (angleShift n i) u:=by
    fin_cases i
    · simpa using (((hasDerivAt_id' u).const_mul (angleShift n 0)).add_const (angleShift n 1*s 1))
    · simpa using (((hasDerivAt_id' u).const_mul (angleShift n 1)).const_add (angleShift n 0*s 0))
  have H:=((D.ofReal_comp).const_mul Complex.I).cexp
  unfold gaugeAlong windingGauge phase
  simpa [mul_assoc,mul_comm,mul_left_comm] using H

theorem gauge_actual_shift(n:Z2)(s:V2)(i:Fin 2)(u:ℝ):
    -Complex.I*deriv (gaugeAlong n s i) u/gaugeAlong n s i u=(angleShift n i:ℂ):=by
  rw [(gaugeAlong_deriv _ _ _ _).deriv,←mul_assoc,←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul,
    mul_div_cancel_right₀ _ (show gaugeAlong n s i u≠0 from phase_nonzero _)]

#print axioms joint_exact_period
#print axioms gauge_actual_shift
end AdS5CFT4.Localization.TorusReduction
