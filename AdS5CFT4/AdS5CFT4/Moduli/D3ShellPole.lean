import AdS5CFT4.Moduli.D3ShellMean

/-! A source exactly on the integration sphere is one genuinely null
point for the original S5 measure, not a finite contribution hidden by
the mathematical totalization of division. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell
open MeasureTheory Set Filter Metric Real
open scoped ENNReal

theorem shell_pole_null(u:FiveSphere):sphereMeasure {u}=0:=by
  let f:ℝ→ℝ≥0∞:=({1}:Set ℝ).indicator (fun _=>1)
  have fm:Measurable f:=measurable_const.indicator (measurableSet_singleton 1)
  have J:=actual_sphere_angular_measure u.val (mem_sphere_zero_iff_norm.mp u.property) f fm
  have A:angularMoment f=0:=by
    unfold angularMoment
    calc
      _=∫⁻θ in Ioo (0:ℝ) π,(0:ℝ≥0∞):=by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ ht
        have N:cos θ≠1:=by
          intro E
          exact ht.1.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [ht.1,Real.pi_pos]) (by linarith [ht.2,Real.pi_pos])).mp E)
        simp [f,N]
      _=0:=lintegral_zero
  rw [A,mul_zero] at J
  let S:Set FiveSphere:={ω|inner ℝ u.val ω.val=1}
  have Sm:MeasurableSet S:=measurableSet_eq_fun (by fun_prop) measurable_const
  have E:(fun ω:FiveSphere=>f (inner ℝ u.val ω.val))=S.indicator (fun _=>1):=by
    funext ω
    by_cases h:inner ℝ u.val ω.val=1 <;>simp [f,S,h]
  rw [E,lintegral_indicator_const Sm,one_mul] at J
  have sub:{u}⊆S:=by
    intro ω h
    have h':ω=u:=mem_singleton_iff.mp h
    subst ω
    change inner ℝ u.val u.val=1
    rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp u.property,one_pow]
  exact le_antisymm ((measure_mono sub).trans (le_of_eq J)) bot_le

theorem unitGreen_ae_regular(u:FiveSphere):
    ∀ᵐω:FiveSphere ∂sphereMeasure,ω.val-u.val≠0:=by
  have E:∀ᵐω:FiveSphere ∂sphereMeasure,ω∉({u}:Set FiveSphere):=ae_iff.mpr (by simpa using shell_pole_null u)
  filter_upwards [E] with ω h
  intro q
  apply h
  exact mem_singleton_iff.mpr (Subtype.ext (sub_eq_zero.mp q))

#print axioms shell_pole_null
#print axioms unitGreen_ae_regular
end AdS5CFT4.Moduli.Multi.Shell
