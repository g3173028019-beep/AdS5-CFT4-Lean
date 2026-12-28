import AdS5CFT4.Perturbative.BFKLNLOZeroSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Positive Laplace representation of the actual NLO beta-prime series.
Pair the signed series before summing its positive Laplace densities.
The transformed integrals are genuinely integrable on the full
positive half-line and the interchange is absolute. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.NLO
open Real MeasureTheory Set Filter
open scoped Topology

def lap (c t : ℝ) : ℝ := t*Real.exp (-(c*t))
theorem lap_mass {c : ℝ} (C : 0<c) :
    (∫t in Ioi (0:ℝ),lap c t)=1/c^2 := by
  have A:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=c) (by norm_num) C
  have G:Real.Gamma 2=1:=by simpa using Real.Gamma_nat_eq_factorial 1
  unfold lap
  norm_num [G,Real.rpow_one,div_pow] at A
  simpa [one_div] using A
theorem lap_L1 {c : ℝ} (C : 0<c) :
    IntegrableOn (lap c) (Ioi (0:ℝ)) := by
  apply Integrable.of_integral_ne_zero
  rw [lap_mass C]
  positivity

def pairLap (k r : ℕ) (t : ℝ) :=
  lap ((k:ℝ)+2*r+1) t-lap ((k:ℝ)+2*r+2) t

theorem pairLap_nonneg (k r : ℕ) {t : ℝ} (T : 0≤t) :
    0≤pairLap k r t := by
  unfold pairLap lap
  apply sub_nonneg.mpr (mul_le_mul_of_nonneg_left ?_ T)
  apply Real.exp_le_exp.mpr
  linarith
theorem pairLap_L1 (k r : ℕ) : IntegrableOn (pairLap k r) (Ioi (0:ℝ)) :=
  (lap_L1 (by positivity)).sub (lap_L1 (by positivity))
theorem pairLap_mass (k r : ℕ) :
    (∫t in Ioi (0:ℝ),pairLap k r t)=pair k r := by
  unfold pairLap pair a
  rw [integral_sub (lap_L1 (by positivity)) (lap_L1 (by positivity)),
    lap_mass (by positivity),lap_mass (by positivity)]
  push_cast
  congr 1 <;>ring

def betaDensity (k : ℕ) (t : ℝ) := lap ((k:ℝ)+1) t/(1+Real.exp (-t))

theorem beta_geom (k : ℕ) {t : ℝ} (T : 0<t) : HasSum (fun r=>pairLap k r t) (betaDensity k t) := by
  have E : Real.exp (-2*t)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have C:= (hasSum_geometric_of_lt_one (Real.exp_pos _).le E).mul_left
    (t*Real.exp (-((k:ℝ)+1)*t)*(1-Real.exp (-t)))
  have X:betaDensity k t=
    (t*Real.exp (-((k:ℝ)+1)*t)*(1-Real.exp (-t)))*(1-Real.exp (-2*t))⁻¹ := by
    unfold betaDensity lap
    rw [show -2*t= -t+-t by ring,Real.exp_add]
    have D:Real.exp (-t)<1:=Real.exp_lt_one_iff.mpr (by linarith)
    field_simp [sub_ne_zero.mpr (by nlinarith [Real.exp_pos (-t),D] : (1:ℝ)≠Real.exp (-t)*Real.exp (-t)),
      show (1:ℝ)+Real.exp (-t)≠0 by positivity]
    have Q:1-Real.exp (-t)^2≠0:=by nlinarith [Real.exp_pos (-t),D]
    field_simp [Q] <;>ring
  rw [X]
  apply C.congr_fun
  intro r
  unfold pairLap lap
  rw [←Real.exp_natCast_mul]
  have A: -(((k:ℝ)+2*(r:ℝ)+1)*t)= -((k:ℝ)+1)*t+(r:ℝ)*(-2*t) := by ring
  have B: -(((k:ℝ)+2*(r:ℝ)+2)*t)= -((k:ℝ)+1)*t+(r:ℝ)*(-2*t)+(-t) := by ring
  rw [A,B,Real.exp_add,Real.exp_add,Real.exp_add]
  ring

theorem betaDensity_mass (k : ℕ) :
    (∫t in Ioi (0:ℝ),betaDensity k t)=b k := by
  have E (r:ℕ):(∫t in Ioi (0:ℝ),‖pairLap k r t‖)=pair k r := by
    rw [←pairLap_mass]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t T
    exact Real.norm_of_nonneg (pairLap_nonneg k r (mem_Ioi.mp T).le)
  have S:Summable (fun r:ℕ=>∫t in Ioi (0:ℝ),‖pairLap k r t‖):=by
    simp_rw [E];exact pair_summable k
  have G:(fun t=>∑'r,pairLap k r t)=ᵐ[volume.restrict (Ioi (0:ℝ))]betaDensity k := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t T
    exact (beta_geom k (mem_Ioi.mp T)).tsum_eq
  rw [←integral_congr_ae G,←integral_tsum_of_summable_integral_norm (pairLap_L1 k) S]
  simp_rw [pairLap_mass]
  exact (β_pair k).symm

theorem betaDensity_L1 (k : ℕ) : IntegrableOn (betaDensity k) (Ioi (0:ℝ)) := by
  apply Integrable.of_integral_ne_zero
  rw [betaDensity_mass]
  exact (b_pos k).ne'

end AdS5CFT4.Perturbative.Regge.NLO
#print axioms AdS5CFT4.Perturbative.Regge.NLO.betaDensity_mass
#print axioms AdS5CFT4.Perturbative.Regge.NLO.betaDensity_L1
