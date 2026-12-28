import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! Independent quantitative regularity of a scalar
resolvent around a nonzero real transition energy. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Filter Set
open scoped Topology

lemma scalar_resolvent_error (a b η:ℝ)(B:b≠0):
    ‖(a:ℂ)/(Complex.I*(η:ℂ)-(b:ℂ)) + (a/b:ℝ)‖≤
       |η| *(|a| /|b| ^2):=by
  have N:Complex.I*(η:ℂ)-(b:ℂ)≠0:=by
    intro H
    have J:=congrArg Complex.re H
    simp [Complex.mul_re,B] at J
  have C:(b:ℂ)≠0:=by exact_mod_cast B
  have E:(a:ℂ)/(Complex.I*(η:ℂ)-(b:ℂ))+(a/b:ℝ)=
      (a:ℂ)*Complex.I*(η:ℂ)/((b:ℂ)*(Complex.I*(η:ℂ)-(b:ℂ))):=by
    push_cast
    field_simp [N,C]
    ring
  rw [E,norm_div,norm_mul,norm_mul,Complex.norm_I,mul_one,norm_mul,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,Real.norm_eq_abs]
  have H: |b| ≤ ‖Complex.I*(η:ℂ)-(b:ℂ)‖:=by
    simpa [Complex.mul_re,abs_neg] using Complex.abs_re_le_norm (Complex.I*(η:ℂ)-(b:ℂ))
  calc
    _≤|a| *|η| /(|b| *|b|):=div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_pos (abs_pos.mpr B) (abs_pos.mpr B)) (mul_le_mul_of_nonneg_left H (abs_nonneg _))
    _=_:=by ring

theorem scalar_resolvent_limit (a b:ℝ)(B:b≠0):
    Tendsto (fun η:ℝ=>(a:ℂ)/(Complex.I*(η:ℂ)-(b:ℂ))) (nhdsWithin (0:ℝ) (Ioi 0))
      (nhds (-((a/b:ℝ):ℂ))) :=by
  have H : Tendsto (fun η : ℝ => |η| *(|a| /|b| ^2)) (nhdsWithin (0:ℝ) (Ioi 0)) (nhds (0:ℝ)):=by
    have J : Continuous (fun η:ℝ=> |η| *(|a| /|b| ^2)):=by fun_prop
    have K := J.continuousAt (x:=0)
    have L : Tendsto (fun η:ℝ=> |η| *(|a| /|b| ^2)) (nhds (0:ℝ)) (nhds (0:ℝ)):=by
      simpa only [abs_zero,zero_mul] using K.tendsto
    exact L.mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds] at H ⊢
  intro ε hε
  filter_upwards [H ε hε] with η hη
  rw [dist_eq_norm,sub_neg_eq_add]
  exact (scalar_resolvent_error a b η B).trans_lt (by simpa [Real.dist_eq,abs_of_nonneg] using hη)

#print axioms scalar_resolvent_error
#print axioms scalar_resolvent_limit
end AdS5CFT4.SUSY.ThermalLehmann
