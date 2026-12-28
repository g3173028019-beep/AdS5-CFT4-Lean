import AdS5CFT4.SUSY.HarmonicZeroRotation
import AdS5CFT4.SUSY.HarmonicRotationGroup

/-! The actual full physical two-site harmonic link has zero
energy iff the unprojected site rotation fixes the genuine
physical Fock state at every angle. The result distinguishes
zero anomalous one-loop link from arbitrary protected quantum
multiplets. General marked compressions require exact closure
if used as restrictions of the physical density. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open MeasureTheory Set
open scoped Classical Interval

lemma zero_operator_of_fixed (v:PairFock)(H:∀θ∈Ioo 0 (Real.pi/2),T θ (physical v)=physical v):
    integratedH v=0:=by
  by_contra N
  have E:=actual_integrated_test (gramRight (integratedH v)) v
  change (∫ θ in (0:ℝ)..Real.pi/2,
    gram (integratedH v) (measureW θ • angular θ v))=gram (integratedH v) (integratedH v) at E
  have Z: (∫ θ in (0:ℝ)..Real.pi/2,gram (integratedH v) (measureW θ • angular θ v))=0:=by
    calc
      _ = (∫ θ in (0:ℝ)..Real.pi/2,(0:ℂ)) := ?_
      _ = 0 := intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
    intro θ hθ
    have A:angular θ v=0:=by
      change physical (physical v-T θ (physical v))=0
      rw [H θ hθ,sub_self,map_zero]
    simp [A]
  rw [Z] at E
  have P:=gram_positive _ N
  rw [←E,Complex.zero_re] at P
  exact (lt_irrefl 0) P

theorem actual_kernel_iff (v:PairFock):
    integratedH v=0 ↔ ∀θ:ℝ,T θ (physical v)=physical v:=by
  constructor
  · intro H
    have G:(gram v (integratedH v)).re=0:=by simp [H]
    apply all_fixed_of_interior
    intro θ hθ
    exact zero_implies_rotation v G hθ
  · intro H
    exact zero_operator_of_fixed v (fun θ _=>H θ)

theorem actual_zero_energy_iff (v:PairFock):
    (gram v (integratedH v)).re=0 ↔ integratedH v=0:=by
  constructor
  · intro H
    exact zero_operator_of_fixed v (fun θ hθ=>zero_implies_rotation v H hθ)
  · intro H
    simp [H]

theorem actual_physical_kernel (v:PairFock)(P:physical v=v):
    integratedH v=0 ↔ ∀θ:ℝ,T θ v=v:=by
  simpa only [P] using actual_kernel_iff v

#print axioms actual_kernel_iff
#print axioms actual_zero_energy_iff
#print axioms actual_physical_kernel
end AdS5CFT4.SUSY.HarmonicPair
