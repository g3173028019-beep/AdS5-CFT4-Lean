import AdS5CFT4.Perturbative.QSCComplexLineTail
import AdS5CFT4.Perturbative.QSCComplexLineResponse

/-! A rigorously controlled derivative of the actual
finite-height Konishi algorithm. Cauchy's integral
estimate on a genuine parameter circle turns the
uniform physical tail into a derivative bound with
the same order n^-16. This is a prospective numerical
Jacobian certificate, not a verified numerical root. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Metric
open scoped Matrix.Norms.Operator

theorem entire_deriv_diff_bound(f g:ℂ→ℂ)(F:Differentiable ℂ f)(G:Differentiable ℂ g)(u:ℂ)
    (r M:ℝ)(R:0<r)(B:∀v∈sphere u r,‖f v-g v‖≤M):
    ‖deriv f u-deriv g u‖≤M/r:=by
  let H:=f-g
  have D:Differentiable ℂ H:=F.sub G
  have V:‖Complex.cderiv r H u‖≤M/r:=Complex.norm_cderiv_le R B
  rw [Complex.cderiv_eq_deriv isOpen_univ D.differentiableOn R (subset_univ _)] at V
  rw [deriv_sub F.differentiableAt G.differentiableAt] at V
  exact V

theorem ComplexLineSeeds.derivativeTail {T:LaurentLine}(S:ComplexLineSeeds T 16)
    (z:ℂ)(Z:0<z.im)(u:ℂ)(r:ℝ)(R:0<r):
    ∃(m:ℕ)(c C:ℝ),1<z.im+(m:ℝ) ∧ 0≤C ∧
      ∀n:ℕ,∀a j,
        ‖deriv (fun v=>ComplexLineSeeds.finite S z (m+n) v a j) u-
          ComplexLineSeeds.response S z u a j‖≤C*actualTailRate c (z.im+(m:ℝ)) n/r:=by
  obtain ⟨m,c,C,Y,C0,H⟩:=ComplexLineSeeds.diskTail S z Z (‖u‖+r)
  refine ⟨m,c,C,Y,C0,?_⟩
  intro n a j
  apply entire_deriv_diff_bound _ _ (ComplexLineSeeds.finiteDiff S z Z (m+n) a j)
    (ComplexLineSeeds.limitDiff S z Z a j) u _ _ R
  intro v V
  have V0:‖v-u‖=r:=mem_sphere_iff_norm.mp V
  have W:‖v‖≤‖u‖+r:=by
    have A:‖v‖=‖(v-u)+u‖:=by rw [sub_add_cancel]
    rw [A]
    linarith [norm_add_le (v-u) u]
  have Q:=H n v (by simpa [mem_closedBall,dist_eq_norm] using W)
  exact (Matrix.norm_apply_le_linfty_opNorm _ a j).trans Q

#print axioms ComplexLineSeeds.derivativeTail
end AdS5CFT4.Perturbative.QSC.MixedQ
