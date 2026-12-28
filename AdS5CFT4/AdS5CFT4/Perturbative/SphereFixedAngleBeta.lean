import AdS5CFT4.Protected.ContactParameters
import AdS5CFT4.Localization.VirasoroEuler

/-! High-energy fixed-angle physical sheet. The actual positive-real
Beta integral has an internal maximum at the angle fraction α; its
Laplace bounds below give the exponential rate usually obtained by
Stirling. This is not continuation of the divergent original sphere
area integral along the physical scattering ray.

Kinematic fractions α,β>0, α+β=1 (α=sin²(θ/2)),
dimensionless energy s=α' S/4. Physical flat-space tree input is
the already independently checked Virasoro–Shapiro Gamma ratio.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.FixedAngle
open Real Set MeasureTheory Filter
open scoped Topology
abbrev μ : Measure ℝ:=volume.restrict (Ioo 0 1)

def angularRate (α β t:ℝ):ℝ:=α*log t+β*log (1-t)
def entropyRate (α β:ℝ):ℝ:=α*log α+β*log β
def betaD (α β s t:ℝ):ℝ:=t^(α*s-1)*(1-t)^(β*s-1)
def betaMass (α β s:ℝ):ℝ:=∫ t,betaD α β s t ∂μ

theorem mass_exact {α β s:ℝ}(ha:0<α)(hb:0<β)(hs:0<s):
    betaMass α β s=Gamma (α*s)*Gamma (β*s)/Gamma (α*s+β*s):=by
  unfold betaMass betaD
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  exact AdS5CFT4.Protected.Witten.Contact.beta_integral (mul_pos ha hs) (mul_pos hb hs)

theorem betaMass_pos {α β s:ℝ}(ha:0<α)(hb:0<β)(hs:0<s):0<betaMass α β s:=by
  rw [mass_exact ha hb hs]
  positivity

theorem betaD_integrable {α β s:ℝ}(ha:0<α)(hb:0<β)(hs:0<s):Integrable (betaD α β s) μ:=
  Integrable.of_integral_ne_zero (betaMass_pos ha hb hs).ne'

theorem betaD_pos (α β s:ℝ){t:ℝ}(ht:t∈Ioo (0:ℝ) 1):0<betaD α β s t:=
  mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)

theorem shape_at_saddle {α β:ℝ}(hab:α+β=1):angularRate α β α=entropyRate α β:=by
  simp only [angularRate,entropyRate,show 1-α=β by linarith]

theorem angular_max {α β t:ℝ}(ha:0<α)(hb:0<β)(hab:α+β=1)(ht:t∈Ioo (0:ℝ) 1):
    angularRate α β t≤entropyRate α β:=by
  have A:=Real.log_le_sub_one_of_pos (div_pos ht.1 ha)
  have B:=Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr ht.2) hb)
  rw [Real.log_div ht.1.ne' ha.ne'] at A
  rw [Real.log_div (sub_pos.mpr ht.2).ne' hb.ne'] at B
  have C:=mul_le_mul_of_nonneg_left A ha.le
  have D:=mul_le_mul_of_nonneg_left B hb.le
  have E:α*(t/α-1)=t-α:=by field_simp [ha.ne'] <;> ring
  have F:β*((1-t)/β-1)=1-t-β:=by field_simp [hb.ne'] <;> ring
  rw [E] at C
  rw [F] at D
  unfold angularRate entropyRate
  linarith

theorem entropy_negative {α β:ℝ}(ha:0<α)(hb:0<β)(hab:α+β=1):entropyRate α β<0:=by
  have A:=mul_neg_of_pos_of_neg ha (log_neg ha (show α<1 by linarith))
  have B:=mul_neg_of_pos_of_neg hb (log_neg hb (show β<1 by linarith))
  exact add_neg A B

theorem density_split (α β s:ℝ){t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    betaD α β s t=exp ((s-1)*angularRate α β t)*betaD α β 1 t:=by
  unfold betaD angularRate
  rw [Real.rpow_def_of_pos ht.1,Real.rpow_def_of_pos (sub_pos.mpr ht.2),
      Real.rpow_def_of_pos ht.1,Real.rpow_def_of_pos (sub_pos.mpr ht.2)]
  rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
  congr 1
  ring

theorem beta_upper {α β s:ℝ}(ha:0<α)(hb:0<β)(hab:α+β=1)(hs:1≤s):
    betaMass α β s≤exp ((s-1)*entropyRate α β)*betaMass α β 1:=by
  unfold betaMass
  rw [←integral_const_mul]
  apply integral_mono_ae (betaD_integrable ha hb (by linarith)) ((betaD_integrable ha hb zero_lt_one).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [density_split α β s ht]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (angular_max ha hb hab ht) (sub_nonneg.mpr hs)))
    (betaD_pos α β 1 ht).le

theorem shape_contAt {α β:ℝ}(ha:0<α)(hb:0<β)(hab:α+β=1):
    ContinuousAt (angularRate α β) α:=by
  unfold angularRate
  have C:ContinuousAt (fun t:ℝ=>log (1-t)) α:=(continuousAt_log (by linarith : 1-α≠0)).comp
    (continuous_const.sub continuous_id).continuousAt
  exact (continuousAt_log ha.ne').const_mul α |>.add (C.const_mul β)

theorem betaD_contAt {α β:ℝ}(ha:0<α)(hb:0<β)(hab:α+β=1):
    ContinuousAt (betaD α β 1) α:=by
  unfold betaD
  apply ContinuousAt.mul
  · apply continuousAt_id.rpow continuousAt_const
    exact Or.inl ha.ne'
  · apply (continuous_const.sub continuous_id).continuousAt.rpow continuousAt_const
    exact Or.inl (by linarith : 1-α≠0)

#print axioms mass_exact
#print axioms angular_max
#print axioms beta_upper
#print axioms density_split
end AdS5CFT4.Perturbative.FixedAngle
