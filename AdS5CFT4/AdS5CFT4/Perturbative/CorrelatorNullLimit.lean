import AdS5CFT4.Perturbative.CorrelatorNullMomentum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! Actual regular pointwise null limit, not a substitution into the
singular original correlator and not an interchange with the loop
integral. Any approaching net whose external distances remain
off-shell eventually is covered, with fixed insertion y separated
from all four external light cones. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CorrelatorNull
open FourMass Finset Filter
open scoped Topology

theorem dist_cont (i j:Fin 4):Continuous (fun x:X=>FourMass.dist (x i) (x j)):=by
  unfold FourMass.dist FourMass.sq dot
  simp only [Pi.sub_apply]
  fun_prop

theorem spoke_cont(y:V ℂ)(i:Fin 4):Continuous (fun x:X=>FourMass.dist (x i) y):=by
  unfold FourMass.dist FourMass.sq dot
  simp only [Pi.sub_apply]
  fun_prop

theorem spokes_cont(y:V ℂ):Continuous (fun x:X=>spokes x y):=by
  unfold spokes
  exact (((spoke_cont y 0).mul (spoke_cont y 1)).mul
    (spoke_cont y 2)).mul (spoke_cont y 3)

theorem Rpoly_cont(h:Harm):Continuous (Rpoly h):=by
  have A:Continuous (a:X→ℂ):=dist_cont 0 1
  have B:Continuous (b:X→ℂ):=dist_cont 1 2
  have C:Continuous (c:X→ℂ):=dist_cont 2 3
  have D:Continuous (FourMass.d:X→ℂ):=dist_cont 3 0
  have S:Continuous (sInv:X→ℂ):=dist_cont 0 2
  have T:Continuous (tInv:X→ℂ):=dist_cont 1 3
  unfold Rpoly
  fun_prop

theorem canceled_cont(h:Harm)(x:X)(y:V ℂ)(κ₁:ℂ)(B:spokes x y≠0):
    ContinuousAt (fun z:X=>canceledRatio h z y κ₁) x:=by
  unfold canceledRatio loopBox
  apply ContinuousAt.mul
  · exact (continuous_const.mul ((Rpoly_cont h).div_const _)).continuousAt
  · have L:ContinuousAt (fun _:X=>κ₁) x:=continuousAt_const
    have R:ContinuousAt (fun z:X=>spokes z y) x:=(spokes_cont y).continuousAt
    exact L.div R B

/-- True ratio along arbitrary actual off-shell approach; the two
independent momentum space invariants appear only after the limit.
The common pointwise loop factor is fixed; singular integration
regions require their own regulator. -/
theorem physical_null_limit {α:Type*}(l:Filter α)(q:α→X)(x:X)
    (h:Harm)(y:V ℂ)(κ₀ κ₁:ℂ)(dA:ℕ)
    (Q:Tendsto q l (𝓝 x))(E:∀ᶠ z in l,external (q z)≠0)
    (C:(dA:ℂ)≠0)(K:κ₀≠0)(H:HP h≠0)(B:spokes x y≠0)(N:nullEdge x):
    Tendsto (fun z=>corr1 h (q z) y κ₀ κ₁ dA/born (edgeCov h (q z) κ₀) dA)
      l (𝓝 (2*amplitude1 x y κ₁)):=by
  have A: Tendsto (fun z=>canceledRatio h (q z) y κ₁) l
      (𝓝 (canceledRatio h x y κ₁)):=
    (canceled_cont h x y κ₁ B).tendsto.comp Q
  rw [null_square_integrand h x y κ₁ N H] at A
  apply A.congr'
  filter_upwards [E] with z hz
  exact (physical_offshell_ratio h (q z) y κ₀ κ₁ dA C K H hz).symm

#print axioms physical_null_limit
end AdS5CFT4.Perturbative.CorrelatorNull
