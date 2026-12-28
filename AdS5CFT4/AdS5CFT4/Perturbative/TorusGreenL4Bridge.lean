import AdS5CFT4.Perturbative.TorusGreenL4
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
/-! L4 and the previously constructed L2 Green series agree as
actual measured functions by independent convergence in measure
and uniqueness of that limit. No embedding theorem is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Complex MeasureTheory Filter Finset
open scoped ENNReal UpperHalfPlane Topology

theorem partial_ae_common(a:Labels→ℝ)(s:Finset Labels):
    (partialAt 4 a s:ℝ×ℝ→ℂ)=ᵐ[cell] partialAt 2 a s:=
  (partialAt_ae 4 a s).trans (partialAt_ae 2 a s).symm

theorem green_partial_l2_limit(z:ℍ):
    Tendsto (fun s:Finset Labels=>partialAt 2 (realGreenCoeff z) s) atTop (𝓝 (green z)):=
  (green_summable z).hasSum

theorem green_partial_l4_limit(z:ℍ):
    Tendsto (fun s:Finset Labels=>partialAt 4 (realGreenCoeff z) s) atTop (𝓝 (green4 z)):=
  (green_l4_summable z).hasSum

theorem green4_ae(z:ℍ):(green4 z:ℝ×ℝ→ℂ)=ᵐ[cell] green z:=by
  have H:=tendstoInMeasure_of_tendsto_Lp (green_partial_l4_limit z)
  have K:=tendstoInMeasure_of_tendsto_Lp (green_partial_l2_limit z)
  exact tendstoInMeasure_ae_unique H (K.congr_left fun s=>(partial_ae_common (realGreenCoeff z) s).symm)

theorem green_memLp_four(z:ℍ):MemLp (green z) 4 cell:=
  (Lp.memLp (green4 z)).ae_eq (green4_ae z)

#print axioms green_memLp_four
end AdS5CFT4.Perturbative.Torus
