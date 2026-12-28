import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Instanton null-rectangle: an independent rapidity-plane residue

For the source Schwinger integral arXiv:1704.00448 (C.5), two opposite
parameter pairs have ratios e^(2x), e^(2y). Upon ε=−a→0⁻ and rescaling
both rapidities by a, the angular density tends to
exp(−2 max(|x|,|y|)). Its actual L¹ mass is 2. This module evaluates
that mass by genuine Fubini and one-dimensional improper integrals,
independently of the quoted double-pole formula (C.6).
-/
noncomputable section
namespace AdS5CFT4.Perturbative.InstantonCusp
open Real Set MeasureTheory Filter
open scoped Topology

abbrev Plane := ℝ×ℝ
abbrev planeMeasure : Measure Plane := (volume:Measure ℝ).prod volume

def coneWeight (p : Plane) : ℝ := exp (-2*max |p.1| |p.2|)

def expAbs (x : ℝ) := exp (-|x|)

theorem expAbs_mass : (∫ x,expAbs x)=2 := by
  unfold expAbs
  rw [integral_comp_abs (f:=fun x:ℝ=>exp (-x)),integral_exp_neg_Ioi_zero]
  ring

theorem expAbs_L1 : Integrable expAbs :=
  Integrable.of_integral_ne_zero (by rw [expAbs_mass];norm_num)

theorem cone_pos (p : Plane) : 0<coneWeight p := exp_pos _

theorem cone_le_prod (p : Plane) : coneWeight p≤expAbs p.1*expAbs p.2 := by
  unfold coneWeight expAbs
  rw [←exp_add]
  apply exp_le_exp.mpr
  linarith [le_max_left |p.1| |p.2|,le_max_right |p.1| |p.2|]

theorem cone_L1 : Integrable coneWeight planeMeasure := by
  apply (expAbs_L1.mul_prod expAbs_L1).mono'
  · exact (by unfold coneWeight;fun_prop : Measurable coneWeight).aestronglyMeasurable
  · exact Eventually.of_forall (fun p=>by rw [Real.norm_eq_abs,abs_of_pos (cone_pos p)];exact cone_le_prod p)

theorem positive_edge_L1 (c : ℝ) :
    IntegrableOn (fun y:ℝ=>exp (-2*max |c| y)) (Ioi (0:ℝ)) := by
  have E : IntegrableOn (fun y:ℝ=>exp (-2*y)) (Ioi (0:ℝ)) :=
    Integrable.of_integral_ne_zero (by rw [integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)];norm_num)
  apply E.mono'
  · exact (by fun_prop : Measurable (fun y:ℝ=>exp (-2*max |c| y))).aestronglyMeasurable
  · exact Eventually.of_forall (fun y=>by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      apply exp_le_exp.mpr
      linarith [le_max_right |c| y])

theorem cone_inner (x : ℝ) :
    (∫ y : ℝ,coneWeight (x,y))=(2*|x| + 1)*exp (-2*|x|) := by
  unfold coneWeight
  rw [integral_comp_abs (f:=fun y:ℝ=>exp (-2*max |x| y))]
  have A := positive_edge_L1 x
  have B := A.mono_set (Ioi_subset_Ioi (abs_nonneg x))
  rw [← intervalIntegral.integral_interval_add_Ioi A B]
  have C : (∫ y in (0:ℝ)..|x|,exp (-2*max |x| y))=|x| * exp (-2*|x|) := by
    rw [intervalIntegral.integral_of_le (abs_nonneg x)]
    calc
      _ = ∫ y in Ioc (0:ℝ) |x|,exp (-2*|x|) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro y hy
        dsimp only; rw [max_eq_left hy.2]
      _ = _ := by simp [MeasureTheory.setIntegral_const,Real.volume_real_Ioc,abs_nonneg x,mul_comm]
  have E : (∫ y in Ioi (|x|),exp (-2*max |x| y))=exp (-2*|x|)/2 := by
    rw [← show -exp ((-2:ℝ)*|x|)/(-2)=exp (-2*|x|)/2 by ring]
    rw [←integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only; rw [max_eq_right (show |x|≤y from le_of_lt hy)]
  rw [C,E]
  ring

theorem first_moment_two :
    (∫ x in Ioi (0:ℝ), x*exp (-2*x))=1/4 := by
  have H:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=2) (by norm_num) (by norm_num)
  norm_num at H
  simpa [neg_mul] using H

theorem first_moment_L1 : IntegrableOn (fun x:ℝ=>x*exp (-2*x)) (Ioi (0:ℝ)) :=
  Integrable.of_integral_ne_zero (by rw [first_moment_two];norm_num)

theorem exp_two_L1 : IntegrableOn (fun x:ℝ=>exp (-2*x)) (Ioi (0:ℝ)) :=
  Integrable.of_integral_ne_zero (by rw [integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)];norm_num)

theorem cone_mass : (∫ p,coneWeight p ∂planeMeasure)=2 := by
  rw [integral_prod coneWeight cone_L1]
  simp_rw [cone_inner]
  rw [integral_comp_abs (f:=fun x:ℝ=>(2*x+1)*exp (-2*x))]
  have E : (∫ x in Ioi (0:ℝ),(2*x+1)*exp (-2*x))=
      2*(∫ x in Ioi (0:ℝ),x*exp (-2*x))+
      ∫ x in Ioi (0:ℝ),exp (-2*x) := by
    simp_rw [add_mul,one_mul,mul_assoc]
    rw [integral_add (first_moment_L1.const_mul 2) exp_two_L1,
      integral_const_mul]
  rw [E,first_moment_two,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]
  norm_num

#print axioms cone_L1
#print axioms cone_mass
end AdS5CFT4.Perturbative.InstantonCusp
