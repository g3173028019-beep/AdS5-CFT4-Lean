import AdS5CFT4.Perturbative.GKPLongSpin
import AdS5CFT4.Perturbative.NullWilsonExchange
import AdS5CFT4.Perturbative.NullCuspArea

/-! # The same null-cusp convention calibrates both independent high-spin limits

Use a single fundamental Wilson color trace/string and independent log light-ray
cutoffs, each one unit wide. In this convention the high-spin scaling function
is eight times the coefficient; in log scale × geometric rapidity it is four.
The actual high-spin observables are the twist-two light-ray one-loop kernel
and the classical folded-string Noether charges; neither is defined by the
cusp computation. The two different leading coupling regimes do not supply
an all-loop quantum cusp, a nonperturbative interpolation, or a finite-N
string factorization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp
open Real Filter
open scoped Topology
set_option linter.unusedSimpArgs false

def fundWilsonUnit (lam : ℝ) (N : ℕ) :=
  rayAction (lam/N) (Cf N) 1 (exp 1) 1 (exp 1)
def fundStringUnit (T : ℝ) :=areaAction T lightElement 0 1 0 1
def rapidityStringUnit (T : ℝ) :=areaAction T areaElement 0 1 0 1

theorem ray_unit (lam : ℝ) (N : ℕ) :
    fundWilsonUnit lam N=weakFund lam N :=by
  rw [fundWilsonUnit,ray_integral zero_lt_one (Real.exp_pos _) zero_lt_one (Real.exp_pos _)]
  simp [weakFund]
theorem string_unit (T : ℝ) :
    fundStringUnit T=T/(8*π) ∧ rapidityStringUnit T=2*fundStringUnit T := by
  simp [fundStringUnit,rapidityStringUnit,light_area,rapidity_area];ring

/-- The finite-color one-gluon exchange coefficient is a quantity of the two
actual rays, not merely a rescaled harmonic number fitted to an answer. -/
theorem weak_dictionary (lam : ℝ) :
    Tendsto (fun N=>8*fundWilsonUnit lam N) atTop (𝓝 (lam/(2*π^2))) ∧
    Tendsto (fun m : ℕ=>SL2.oneLoop lam (2*m)/log (2*(m:ℝ))) atTop (𝓝 (lam/(2*π^2))) :=by
  refine ⟨?_,SL2.physical_ratio lam⟩
  have H:=(planar_weak lam).const_mul 8
  simpa only [ray_unit,show (8:ℝ)*(lam/(16*π^2))=lam/(2*π^2) by ring] using H

theorem strong_dictionary {T : ℝ} (h : 0<T) (t : ℝ) :
    Tendsto (fun q=>(GKP.energy T q t-GKP.spin T q t)/log (GKP.spin T q t)) atTop (𝓝 (8*fundStringUnit T)) ∧
    8*fundStringUnit T=4*rapidityStringUnit T :=by
  constructor
  · rw [(string_unit _).1,show (8:ℝ)*(T/(8*π))=T/π by ring]
    exact GKP.folded_cusp h t
  · rw [(string_unit _).2];ring

end AdS5CFT4.Perturbative.NullCusp
#print axioms AdS5CFT4.Perturbative.NullCusp.weak_dictionary
#print axioms AdS5CFT4.Perturbative.NullCusp.strong_dictionary
