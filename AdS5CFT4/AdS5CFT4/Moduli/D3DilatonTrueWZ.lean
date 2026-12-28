import AdS5CFT4.Moduli.D3DilatonRiemannNorm
import AdS5CFT4.Moduli.D3DilatonWZTransgression
/-! The actual Weyl-path Euler density uses the true volume, full
Riemann and Ricci squared contractions and scalar curvature. The
geometric conformal identity is now proved, not an input.
Only the physical anomaly coefficient and explicit zero-boundary
flux integration assumptions are separate. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDilaton
open Real MeasureTheory
open scoped Interval
def physicalEuler(u:Scalar4)(x:Vec):ℝ:=
    Real.sqrt (-(confMat u x).det)*(actualRiemSq u x-4*actualRicSq u x+(actualR u x)^2)
def fullWeylTransgression(T:Scalar4)(x:Vec):ℝ:=
    ∫t in (0:ℝ)..1,T.field x*physicalEuler (scalarScale (-t) T) x
theorem original_transgression(T:Scalar4)(x:Vec):
    fullWeylTransgression T x=transgression T x:=by
  unfold fullWeylTransgression transgression
  have h:(fun t:ℝ=>T.field x*physicalEuler (scalarScale (-t) T) x)=
      fun t=>T.field x*eulerFlatDensity (scalarScale (-t) T) x:=by
    funext t;rw [physicalEuler,full_actual_Euler_density]
  rw [h]
theorem full_physical_flat_WZ (T:Scalar4)(J:ThirdJet T)
    (I:(Vec→ℝ)→ₗ[ℝ]ℝ)(Δa:ℝ)
    (stokesW:I (divergence (eulerCurrentW T))=0)
    (stokesVτ:I (divergence (fun x i=>T.field x*eulerCurrentV T x i))=0)
    (stokesWτ:I (divergence (fun x i=>T.field x*eulerCurrentW T x i))=0):
    I (fun x=> -Δa/(16*Real.pi^2)*fullWeylTransgression T x)=I (flatWZ Δa T):=by
  simp_rw [original_transgression]
  exact actual_transgression_flat_WZ T J I Δa stokesW stokesVτ stokesWτ
#print axioms original_transgression
#print axioms full_physical_flat_WZ
end AdS5CFT4.Moduli.CoulombDilaton
