import AdS5CFT4.Localization.WallAllSourceBound
/-! Genuine simultaneous real mass/FI continuity at every collision,
using the recursive quiver Lebesgue integrals and the independent
all-source integrable envelope. -/
noncomputable section
open Real MeasureTheory Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.WallAllSource
open WallHyper WallQuiver WallEnvelope WallRegularity WallZeroIntegral WallMassRay
theorem two_source :∀{n:ℕ}(m e:ℕ→WallHyper.E n)(M E:WallHyper.E n)(B:ℝ),
    (∀k i,|m k i|≤B)→(∀ i,Tendsto (fun k↦m k i) atTop (𝓝 (M i)))→
    (∀ i,Tendsto (fun k↦e k i) atTop (𝓝 (E i)))→
    Tendsto (fun k↦Z n (m k) (e k)) atTop (𝓝 (Z n M E)):=by
  intro n;induction n with
  |zero=>intros;simp [Z]
  |succ n ih=>
    intro m e M E B MB MK EK
    have MM:Tendsto m atTop (𝓝 M):=tendsto_pi_nhds.mpr MK
    let F:=fun (k:ℕ)(x:WallHyper.E n) ↦WallQuiver.inner (m k) (e k 0) (fun w↦Z n w (tail (e k))) x
    let F0:=fun x:WallHyper.E n ↦WallQuiver.inner M (E 0) (fun w↦Z n w (tail E)) x
    have lim (x:WallHyper.E n):Tendsto (fun k↦F k x) atTop (𝓝 (F0 x)):=by
      have L:=ih (fun _↦x) (fun k↦tail (e k)) x (tail E) (∑i,|x i|)
        (fun _ i↦bound_one x i) (fun _↦tendsto_const_nhds) (fun i↦EK i.succ)
      have H:Tendsto (fun k↦(hypers x (m k):ℂ)) atTop (𝓝 (hypers x M:ℂ)):=
        Complex.continuous_ofReal.continuousAt.tendsto.comp ((hyper_cont x).continuousAt.tendsto.comp MM)
      have Q:=plane_limit (EK 0).neg (M:=x) (m:=fun _↦x) (fun _↦tendsto_const_nhds)
      exact (((tendsto_const_nhds (x:=(Δ x:ℂ)^2)).mul H).mul Q).mul L
    have D:=tendsto_integral_of_dominated_convergence (F:=F) (f:=F0) (cap n B)
      (fun k↦(inner_meas (m k) (tail (e k)) (e k 0)).aestronglyMeasurable)
      (cap_L1 _ _)
      (fun k↦ae_of_all _ (all_cap (m k) (tail (e k)) (e k 0) B (MB k)))
      (ae_of_all _ lim)
    have G: Tendsto (fun k↦plane (e k 0) (m k)/(n.factorial:ℂ)) atTop (𝓝 (plane (E 0) M/(n.factorial:ℂ))):=
      (plane_limit (EK 0) MK).div_const _
    simpa only [Z,F,F0] using G.mul D
theorem mirror_all {n:ℕ}(m e:WallHyper.E n):Z n m e=Z n e m:=by
  have L:=two_source (massApprox m) (massApprox e) m e ((∑i,|m i|)+(n:ℝ))
    (approx_bound m) (approx_point m) (approx_point e)
  have R:=two_source (massApprox e) (massApprox m) e m ((∑i,|e i|)+(n:ℝ))
    (approx_bound e) (approx_point e) (approx_point m)
  have K:(fun k↦Z n (WallMassRay.massApprox m k) (WallMassRay.massApprox e k))=ᶠ[atTop]
    (fun k↦Z n (WallMassRay.massApprox e k) (WallMassRay.massApprox m k)):=by
    filter_upwards [WallMassRay.approx_injective m,WallMassRay.approx_injective e] with k H J
    exact WallClosed.mirror _ _ H J
  exact tendsto_nhds_unique (L.congr' K) R
theorem fi_only {n:ℕ}(e:WallHyper.E n):Z n 0 e=(zeroValue e:ℂ):=by rw [mirror_all,zero_value]
#print axioms two_source
#print axioms mirror_all
#print axioms fi_only
end AdS5CFT4.Localization.WallAllSource
