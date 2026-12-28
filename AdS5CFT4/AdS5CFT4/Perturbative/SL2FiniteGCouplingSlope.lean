import AdS5CFT4.Perturbative.SL2FiniteGCountJet
import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate

/-! Actual differentiability in the coupling of the same physical fixed
quantum-number branch. The positive reduced Gaudin ensures that the
implicit branch is locally unique and its coupling slope is the ratio
of the two genuine partials. This is asymptotic, not exact wrapping. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter BES MagnonRep ContinuousLinearMap
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem scalar_invertible {a:ℝ}(A:a≠0):(toSpanSingleton ℝ a).IsInvertible:=by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=toSpanSingleton ℝ a⁻¹)
  all_goals
    ext x
    simp [smul_eq_mul,mul_assoc,A]

theorem actual_SL2_branch_coupling_slope(G:ℝ)(L:ℕ)(K:capSL2 G<(L:ℝ))
    (branch:ℝ→ℝ)(C:ContinuousOn branch (Icc (-G) G))
    (B:∀g∈Icc (-G) G,branch g∈pairChart G)
    (n:ℕ)(N:∀g∈Icc (-G) G,countSL2 g L (branch g)=2*π*(n:ℝ))
    {g:ℝ}(H:|g|<G):
    HasDerivAt branch (-countGPartial L g (branch g)/countPPartial L g (branch g)) g:=by
  let u:ℝ×ℝ:=(g,branch g)
  have G0:0≤G:=(abs_nonneg g).trans H.le
  have Gg:g∈Icc (-G) G:=abs_le.mp H.le
  have U:u∈couplingChart G:=⟨abs_lt.mp H,B g Gg⟩
  have V:couplingChart G∈𝓝 u:=(couplingChart_open G).mem_nhds U
  let f₁:ℝ→ℝ→ℝ→L[ℝ]ℝ:=fun a p=>toSpanSingleton ℝ (countGPartial L a p)
  let f₂:ℝ→ℝ→ℝ→L[ℝ]ℝ:=fun a p=>toSpanSingleton ℝ (countPPartial L a p)
  have df₁:∀ᶠ z in 𝓝 u,HasFDerivAt (fun a=>countSL2 a L z.2) (f₁ z.1 z.2) z.1:=by
    filter_upwards [V] with z Z
    exact (SL2_countG_jet L Z).differentiableAt.hasDerivAt.hasFDerivAt
  have df₂:∀ᶠ z in 𝓝 u,HasFDerivAt (countSL2 z.1 L) (f₂ z.1 z.2) z.2:=by
    filter_upwards [V] with z Z
    exact (SL2_countP_jet L Z).differentiableAt.hasDerivAt.hasFDerivAt
  have cf₁:ContinuousAt (fun z:ℝ×ℝ=>f₁ z.1 z.2) u:=
    (toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp
      ((countG_cont G G0 L u U).continuousAt V)
  have cf₂:ContinuousAt (fun z:ℝ×ℝ=>f₂ z.1 z.2) u:=
    (toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp
      ((countP_cont G G0 L u U).continuousAt V)
  have P:0<countPPartial L g (branch g):=countP_positive U L K
  have I:(f₂ u.1 u.2).IsInvertible:=scalar_invertible P.ne'
  let F:ℝ→ℝ→ℝ:=fun a p=>countSL2 a L p
  have df₁':∀ᶠ z in 𝓝 u,HasFDerivAt (F · z.2) (f₁ z.1 z.2) z.1:=df₁
  have df₂':∀ᶠ z in 𝓝 u,HasFDerivAt (F z.1 ·) (f₂ z.1 z.2) z.2:=df₂
  let ψ:=implicitFunctionOfBivariate df₁' df₂' cf₁ cf₂ I
  have D:=hasStrictFDerivAt_implicitFunctionOfBivariate df₁' df₂' cf₁ cf₂ I
  have E:((-(f₂ u.1 u.2).inverse ∘L f₁ u.1 u.2) (1:ℝ))=
      -countGPartial L g (branch g)/countPPartial L g (branch g):=by
    have T:=I.self_apply_inverse (countGPartial L g (branch g))
    change (f₂ u.1 u.2).inverse (countGPartial L g (branch g)) * countPPartial L g (branch g) = _ at T
    change -(f₂ u.1 u.2).inverse (1*countGPartial L g (branch g))=_
    rw [one_mul]
    apply (eq_div_iff P.ne').mpr
    linarith [T]
  have S:HasDerivAt ψ (-countGPartial L g (branch g)/countPPartial L g (branch g)) g:=by
    have J:=D.hasFDerivAt.hasDerivAt
    rw [E] at J
    exact J
  have W:Icc (-G) G∈𝓝 g:=Icc_mem_nhds (abs_lt.mp H).1 (abs_lt.mp H).2
  have T:Tendsto (fun a:ℝ=>(a,branch a)) (𝓝 g) (𝓝 u):=
    continuousAt_id.prodMk ((C g Gg).continuousAt W)
  have R:=T.eventually
    (eventually_apply_eq_iff_implicitFunctionOfBivariate df₁' df₂' cf₁ cf₂ I)
  have J:ψ=ᶠ[𝓝 g] branch:=by
    filter_upwards [R,W] with a A Ha
    apply A.mp
    exact (N a Ha).trans (N g Gg).symm
  exact S.congr_of_eventuallyEq J.symm

#print axioms actual_SL2_branch_coupling_slope
end AdS5CFT4.Perturbative.BetheFiniteG
