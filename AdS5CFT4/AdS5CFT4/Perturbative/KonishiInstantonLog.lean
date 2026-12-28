import AdS5CFT4.Perturbative.KonishiInstantonUV
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! # The actual logarithmic cutoff coefficient, with all integrals in R^4

Use r=exp(-T u), 0≤u≤1, to transform the normalized cutoff integral
to the unit-interval average. A second dominated convergence proves
the asymptotic actual logarithm, not only a pointwise 1/r density.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiInstanton
open Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten (E4)
open scoped Topology

def cutoff (y : E4) (T : ℝ) :=
  ∫ r in exp (-T)..1,(∫ x:E4,full r y x)/r

theorem cutoff_substitution {y : E4} (hy : y≠0) {T : ℝ} (hT : 0<T) :
    cutoff y T/T = ∫ u in (0:ℝ)..1,massProfile y (exp (-T*u)) := by
  let f (u : ℝ) := exp (-T*u)
  let df (u : ℝ) := -T*exp (-T*u)
  let g (r : ℝ) := massProfile y r/r
  have D (u : ℝ) : HasDerivAt f (df u) u := by
    simpa [f,df,mul_comm] using (((hasDerivAt_id u).const_mul (-T)).exp)
  have G : ContinuousOn g (f '' uIcc (0:ℝ) 1) := by
    unfold g
    apply (mass_continuous hy).continuousOn.div continuousOn_id
    rintro s ⟨u,_,rfl⟩
    exact (exp_pos _).ne'
  have J := intervalIntegral.integral_comp_mul_deriv' (f:=f) (f':=df) (g:=g)
    (fun u _=>D u) (by unfold df;fun_prop) G
  have E (u : ℝ) : (g ∘ f) u * df u=(-T)*massProfile y (f u) := by
    change massProfile y (exp (-T*u))/exp (-T*u)*(-T*exp (-T*u))=(-T)*massProfile y (exp (-T*u))
    field_simp [(exp_pos (-T*u)).ne'] <;> ring
  simp_rw [E,intervalIntegral.integral_const_mul] at J
  have F0 : f 0=1 := by simp [f]
  have F1 : f 1=exp (-T) := by simp [f]
  rw [F0,F1,intervalIntegral.integral_symm (a:=exp (-T)) (b:=1)] at J
  have I : cutoff y T=∫ r in exp (-T)..1,g r := by
    apply intervalIntegral.integral_congr
    intro r hr
    have hp : 0<r := by
      rw [uIcc_of_le (exp_le_one_iff.mpr (by linarith))] at hr
      exact (exp_pos _).trans_le hr.1
    change (∫ x:E4,full r y x)/r=massProfile y r/r
    rw [full_mass hp hy]
    rfl
  rw [I]
  apply (div_eq_iff hT.ne').mpr
  change (∫ r in exp (-T)..1,g r)=(∫ u in (0:ℝ)..1,massProfile y (f u))*T
  nlinarith only [J]

theorem average_limit {y : E4} (hy : y≠0) :
    Tendsto (fun T:ℝ=>∫ u in (0:ℝ)..1,massProfile y (exp (-T*u))) atTop
      (𝓝 (massProfile y 0)) := by
  let B : ℝ := 2*(π^2/20)*((‖y‖/2)^12)⁻¹
  have bound : Integrable (fun _ : ℝ=>B) (volume.restrict (Ioo (0:ℝ) 1)) := by
    apply integrable_const
  have E : Tendsto (fun T:ℝ=>∫ u in Ioo (0:ℝ) 1,massProfile y (exp (-T*u))) atTop
      (𝓝 (∫ u in Ioo (0:ℝ) 1,massProfile y 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _=>B)
      (Eventually.of_forall (fun T=>((mass_continuous hy).comp (by fun_prop)).aestronglyMeasurable))
      (Eventually.of_forall (fun T=>ae_of_all _ (fun u=>mass_bound hy (exp (-T*u))))) bound ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u hu
    have L : Tendsto (fun T:ℝ=>-T*u) atTop atBot := by
      exact (tendsto_mul_const_atBot_of_pos hu.1).mpr (tendsto_neg_atTop_atBot (G:=ℝ))
    exact (mass_continuous hy).continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp L)
  simp only [←intervalIntegral.integral_of_le zero_le_one,←integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_const,sub_zero,one_smul] at E
  exact E

theorem actual_cutoff_logarithm {y : E4} (hy : y≠0) :
    Tendsto (fun T:ℝ=>cutoff y T/T) atTop (𝓝 (π^2/(10*‖y‖^12))) := by
  rw [←mass_zero y]
  apply (average_limit hy).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact (cutoff_substitution hy hT).symm

#print axioms cutoff_substitution
#print axioms actual_cutoff_logarithm
end AdS5CFT4.Perturbative.KonishiInstanton
