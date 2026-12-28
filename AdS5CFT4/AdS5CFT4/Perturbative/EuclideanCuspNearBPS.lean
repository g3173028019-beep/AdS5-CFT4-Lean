import AdS5CFT4.Perturbative.EuclideanCuspCutoff
import AdS5CFT4.Localization.NearBPSCuspWeakLimit
/-! Independent finite-angle comparison of the actually integrated
weak-coupling cusp with the finite-N DGRT matrix-model result.
Only their first weak coefficient is equated, not the full finite
coupling generalized cusp Ward identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.EuclideanCusp
open Real Filter Set
open scoped Topology

def color(N:ℕ):ℝ:=((N:ℝ)^2-1)/(2*N)

def coefficient(N:ℕ)(g φ θ:ℝ):ℝ:=g*color N/(4*π^2)*(cos φ-cos θ)*(φ/sin φ)

theorem actual_cusp_coefficient(N:ℕ)(g φ θ:ℝ)(P:0<φ)(Q:φ<π):
    Tendsto (fun L=>cuspCut g (color N) φ θ L/L) atTop (𝓝 (coefficient N g φ θ)):=
  actual_cusp_oneLoop _ _ _ _ P Q

theorem nearBPS_jet(N:ℕ)(g φ:ℝ)(P:0<φ)(Q:φ<π):
    HasDerivAt (coefficient N g φ) (g*color N/(4*π^2)*φ) φ:=by
  have H:=(((hasDerivAt_cos φ).const_sub (cos φ)).const_mul (g*color N/(4*π^2))).mul_const (φ/sin φ)
  convert H using 1
  · funext θ;unfold coefficient;ring
  · field_simp [(sin_pos_of_pos_of_lt_pi P Q).ne'] <;> ring

theorem finite_color_match(N:ℕ)(N0:0<N)(φ:ℝ):
    1/(N:ℝ)*color N/(4*π^2)*φ=
      AdS5CFT4.Localization.NearBPSCusp.weakColor N*φ/(8*π^2):=by
  have NN:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  unfold color AdS5CFT4.Localization.NearBPSCusp.weakColor
  field_simp [NN,pi_ne_zero] <;> ring

theorem independently_matched_weak_nearBPS(N:ℕ)(N0:0<N)(φ:ℝ)(P:0<φ)(Q:φ<π):
    Tendsto (fun lam:ℝ=>AdS5CFT4.Localization.NearBPSCusp.H N lam φ/lam) (𝓝[>] 0)
      (𝓝 (deriv (coefficient N (1/(N:ℝ)) φ) φ)):=by
  rw [(nearBPS_jet N (1/(N:ℝ)) φ P Q).deriv,finite_color_match N N0 φ]
  exact AdS5CFT4.Localization.NearBPSCusp.actual_weak N N0 (by rwa [abs_of_pos P])

#print axioms independently_matched_weak_nearBPS
end AdS5CFT4.Perturbative.EuclideanCusp
