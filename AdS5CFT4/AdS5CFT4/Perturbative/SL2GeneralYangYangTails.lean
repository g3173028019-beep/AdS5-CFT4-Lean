import AdS5CFT4.Perturbative.QSCHahnYangYangAction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! # Coercive tails of the actual noncompact logarithmic Bethe primitive.
For any positive scale c and arbitrarily small η>0, the true even
primitive has global lower bound (π/2−η)|x|−C. This is a rigorous
uniform tail bound from the measured derivative, not a formal
large-rapidity expansion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.General
open AdS5CFT4.Perturbative.QSC.Hahn
open Real Set Filter
open scoped Topology

theorem atanPrimitive_even(c x:ℝ):atanPrimitive c (-x)=atanPrimitive c x:=by
  unfold atanPrimitive
  rw [mul_neg,Real.arctan_neg,neg_sq]
  ring

theorem atanPrimitive_nonneg {c:ℝ}(C:0 < c){x:ℝ}(X:0≤x):0≤atanPrimitive c x:=by
  have DF:Differentiable ℝ (atanPrimitive c):=fun t=>(atanPrimitive_jet C.ne' t).differentiableAt
  have M:MonotoneOn (atanPrimitive c) (Ici 0):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact DF.continuous.continuousOn
    · exact DF.differentiableOn
    · intro t H
      rw [(atanPrimitive_jet C.ne' t).deriv]
      exact Real.arctan_nonneg.mpr (mul_nonneg C.le (interior_subset H))
  have E:=M (show (0:ℝ)∈Ici 0 from mem_Ici.mpr (le_refl _)) X X
  simpa [atanPrimitive] using E

theorem atanPrimitive_abs(c x:ℝ):atanPrimitive c |x|=atanPrimitive c x:=by
  rcases le_total 0 x with X|X
  · rw [abs_of_nonneg X]
  · rw [abs_of_nonpos X,atanPrimitive_even]

theorem primitive_global_linear_lower {c η:ℝ}(C:0 < c)(E:0 < η)(H:η < π/2):
    ∃B≥0,∀x:ℝ,(π/2-η)*|x|-B≤atanPrimitive c x:=by
  let a:ℝ:=π/2-η
  have A:0 < a:=sub_pos.mpr H
  have T:Tendsto (fun x:ℝ=>arctan (c*x)) atTop (𝓝 (π/2)):=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_const_mul_atTop_of_pos C).mpr tendsto_id)
  obtain ⟨R,Hr⟩:=eventually_atTop.1 ((tendsto_order.1 T).1 a (by dsimp [a];linarith))
  let M:=max 0 R
  have M0:0≤M:=le_max_left _ _
  have RM:R≤M:=le_max_right _ _
  let F:ℝ→ℝ:=fun x=>atanPrimitive c x-a*x
  have Fjet(x:ℝ):HasDerivAt F (arctan (c*x)-a) x:=by
    convert (atanPrimitive_jet C.ne' x).sub ((hasDerivAt_id' x).const_mul a) using 1 <;> ring
  have FD:Differentiable ℝ F:=fun x=>(Fjet x).differentiableAt
  have FM:MonotoneOn F (Ici M):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici M) FD.continuous.continuousOn FD.differentiableOn
    intro x X
    rw [(Fjet x).deriv]
    exact sub_nonneg.mpr (Hr x (RM.trans (interior_subset X))).le
  refine ⟨a*M,mul_nonneg A.le M0,?_⟩
  intro x
  rw [←atanPrimitive_abs c x]
  change a*|x|-a*M≤atanPrimitive c |x|
  by_cases X: M≤|x|
  · have G:=FM (show M∈Ici M from mem_Ici.mpr (le_refl _)) X X
    change atanPrimitive c M-a*M≤atanPrimitive c |x|-a*|x| at G
    have N:=atanPrimitive_nonneg C M0
    linarith
  · have G:=mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge X)) A.le
    have N:=atanPrimitive_nonneg C (abs_nonneg x)
    linarith
end AdS5CFT4.Perturbative.SL2.General
#print axioms AdS5CFT4.Perturbative.SL2.General.primitive_global_linear_lower
