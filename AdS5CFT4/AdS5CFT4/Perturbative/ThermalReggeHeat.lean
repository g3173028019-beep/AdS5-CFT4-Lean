import AdS5CFT4.Perturbative.ThermalReggeCore
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact measured massive Yukawa heat representation
of the real absorptive-envelope specialization of the
Regge kernel. For τ>0 retain the actual e^{-τ(k²+μ²)}
weight and the true momentum denominator. Fubini is
justified by positive-mass exponential large proper-time
control. This representation exposes the saddle/pole
separation in real impact space, without extrapolating a
fixed impact saddle to the ballistic regime. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalRegge
open Real Complex Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

abbrev heatMeasure(a:ℝ):Measure ℝ:=volume.restrict (Ioi a)
def heatOsc3 (t:ℝ)(x q:Q3):ℂ:=
  Complex.exp (-(t:ℂ)*(‖q‖:ℂ)^2+Complex.I*(⟪x,q⟫:ℂ))

def massiveHeat (m t:ℝ)(x q:Q3):ℂ:=
  Complex.exp (-(t:ℂ)*((‖q‖:ℂ)^2+(m:ℂ)^2)+Complex.I*(⟪x,q⟫:ℂ))

theorem massive_split (m t:ℝ)(x q:Q3):
    massiveHeat m t x q=((Real.exp (-t*m^2):ℝ):ℂ)*heatOsc3 t x q:=by
  unfold massiveHeat heatOsc3
  push_cast
  rw [←Complex.exp_add]
  congr 1;ring

theorem gaussian3_exact {t:ℝ}(T:0 < t)(x:Q3):
    (∫q,heatOsc3 t x q)=((((Real.pi/t)^(3/2:ℝ))*Real.exp (-‖x‖^2/(4*t)):ℝ):ℂ):=by
  have H:=GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b:=(t:ℂ)) (show 0<(t:ℂ).re from T) Complex.I x
  unfold heatOsc3
  rw [H]
  push_cast
  rw [Complex.ofReal_cpow (by positivity:0≤Real.pi/t)]
  push_cast
  norm_num [Fintype.card_fin,Complex.I_sq]
  <;>ring

theorem heat_osc3_norm(t:ℝ)(x q:Q3):
    ‖heatOsc3 t x q‖=Real.exp (-t*‖q‖^2):=by
  unfold heatOsc3
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    ←Complex.ofReal_pow,Complex.neg_re]

theorem heat3_integrable {t:ℝ}(T:0 < t)(x:Q3):
    Integrable (heatOsc3 t x) volume:=
  GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b:=(t:ℂ)) (show 0<(t:ℂ).re from T) Complex.I x

theorem massive_heat_mass {t:ℝ}(T:0 < t)(m:ℝ)(x:Q3):
    (∫q,‖massiveHeat m t x q‖)=Real.exp (-t*m^2)*(Real.pi/t)^(3/2:ℝ):=by
  simp_rw [massive_split,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),heat_osc3_norm]
  rw [integral_const_mul,GaussianFourier.integral_rexp_neg_mul_sq_norm T,
    show Module.finrank ℝ Q3=3 by simp [Q3]]
  norm_num

theorem massive_majorant {a m:ℝ}(A:0 < a)(M:0 < m):
    Integrable (fun t:ℝ=>Real.exp (-t*m^2)*(Real.pi/t)^(3/2:ℝ)) (heatMeasure a):=by
  have E:Integrable (fun t:ℝ=>Real.exp (-(m^2)*t)) (heatMeasure a):=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos M)) a
  apply (E.const_mul ((Real.pi/a)^(3/2:ℝ))).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  have P:0 < t:=A.trans T
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have R:(Real.pi/t)^(3/2:ℝ)≤(Real.pi/a)^(3/2:ℝ):=
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left Real.pi_pos.le A T.le) (by norm_num)
  rw [show -(m^2)*t= -t*m^2 by ring,mul_comm ((Real.pi/a)^(3/2:ℝ))]
  exact mul_le_mul_of_nonneg_left R (exp_pos _).le

theorem massive_true_Fubini {a m:ℝ}(A:0 < a)(M:0 < m)(x:Q3):
    Integrable (fun p:ℝ×Q3=>massiveHeat m p.1 x p.2) ((heatMeasure a).prod volume):=by
  have E:Measurable (fun p:ℝ×Q3=>massiveHeat m p.1 x p.2):=by unfold massiveHeat;fun_prop
  apply (integrable_prod_iff E.aestronglyMeasurable).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    simp_rw [massive_split]
    exact (heat3_integrable (A.trans T) x).const_mul _
  · apply Integrable.congr (massive_majorant A M)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact (massive_heat_mass (A.trans T) m x).symm

def massiveMomentum (m a:ℝ)(x q:Q3):ℂ:=
  massiveHeat m a x q/((‖q‖:ℂ)^2+(m:ℂ)^2)

theorem massive_schwinger {m:ℝ}(M:0 < m)(a:ℝ)(x q:Q3):
    (∫t in Ioi a,massiveHeat m t x q)=massiveMomentum m a x q:=by
  have H:(-((‖q‖:ℂ)^2+(m:ℂ)^2)).re<0:=by
    rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_add,Complex.neg_re,Complex.ofReal_re]
    exact neg_lt_zero.mpr (by positivity)
  have E:(fun t:ℝ=>massiveHeat m t x q)=
      fun t:ℝ=>Complex.exp (-((‖q‖:ℂ)^2+(m:ℂ)^2)*(t:ℂ))*Complex.exp (Complex.I*(⟪x,q⟫:ℂ)):=by
    funext t
    rw [massiveHeat,←Complex.exp_add]
    congr 1;ring
  rw [E,integral_mul_const,integral_exp_mul_complex_Ioi H,massiveMomentum,massiveHeat,Complex.exp_add]
  have P:(‖q‖:ℂ)^2+(m:ℂ)^2≠0:=by
    rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp [P]

theorem actual_massive_heat {a m:ℝ}(A:0 < a)(M:0 < m)(x:Q3):
    (∫q,massiveMomentum m a x q)=
      (((∫t in Ioi a,(Real.pi/t)^(3/2:ℝ)*Real.exp (-t*m^2-‖x‖^2/(4*t))):ℝ):ℂ):=by
  simp_rw [←massive_schwinger M a]
  rw [←integral_integral_swap (massive_true_Fubini A M x)]
  have E:(∫ t in Ioi a, (((Real.pi/t)^(3/2:ℝ)*Real.exp (-t*m^2-‖x‖^2/(4*t))):ℝ):ℂ)=
      (((∫t in Ioi a,(Real.pi/t)^(3/2:ℝ)*Real.exp (-t*m^2-‖x‖^2/(4*t))):ℝ):ℂ):=integral_ofReal
  rw [←E]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  simp_rw [massive_split]
  rw [integral_const_mul,gaussian3_exact (A.trans T),←Complex.ofReal_mul]
  congr 1
  rw [show -t*m^2-‖x‖^2/(4*t)= -t*m^2+(-‖x‖^2/(4*t)) by ring,Real.exp_add]
  ring

#print axioms massive_schwinger
#print axioms actual_massive_heat
end AdS5CFT4.Perturbative.ThermalRegge
