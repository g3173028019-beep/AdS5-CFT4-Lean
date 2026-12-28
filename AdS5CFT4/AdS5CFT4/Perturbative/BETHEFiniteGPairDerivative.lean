import AdS5CFT4.Perturbative.BESRealChargeDifferentiable
import AdS5CFT4.Perturbative.BETHEFiniteGPairLipschitz
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Actual derivative of the full finite-real-coupling BES phase on a
physical opposite-momentum chart. Instead of expanding every term
derivative, use the independently checked literal term Lipschitz
majorant as a bound on its actual derivative. Genuine differentiated
infinite sum on an open interval, not formal charge truncation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Filter Set
open scoped Topology

def pairChart(G:ℝ):Set ℝ:=Ioo (-(BetheFiniteG.radius G)) (BetheFiniteG.radius G)

theorem pairChart_open(G:ℝ):IsOpen (pairChart G):=isOpen_Ioo
theorem pairChart_connected(G:ℝ):IsPreconnected (pairChart G):=isPreconnected_Ioo
theorem pairChart_closed_bound {G p:ℝ}(P:p∈pairChart G):
    |p| ≤ BetheFiniteG.radius G:=abs_le.mpr ⟨P.1.le,P.2.le⟩

theorem pairTerm_lip {g G:ℝ}(H:|g| ≤ G)(k:ℕ×ℕ):
    LipschitzOnWith ⟨pairMajor g k,pairMajor_nonneg g k⟩
      (fun p=>allTerm g p (-p) k) (pairChart G):=by
  apply LipschitzOnWith.of_dist_le_mul
  intro p P q Q
  rw [Real.dist_eq,Real.dist_eq]
  change |allTerm g p (-p) k-allTerm g q (-q) k| ≤ pairMajor g k*|p-q|
  exact pairTerm_diff H (pairChart_closed_bound P) (pairChart_closed_bound Q) k

theorem actual_pair_deriv_bound {g G p:ℝ}(H:|g| ≤ G)(P:p∈pairChart G)(k:ℕ×ℕ):
    ‖deriv (fun x=>allTerm g x (-x) k) p‖ ≤ pairMajor g k:=
  norm_deriv_le_of_lipschitzOn ((pairChart_open G).mem_nhds P) (pairTerm_lip H k)

theorem actual_pair_derivative {g G p:ℝ}(H:|g| ≤ G)(P:p∈pairChart G):
    HasDerivAt (fun x=>theta g x (-x))
      (∑'k:ℕ×ℕ,deriv (fun x=>allTerm g x (-x) k) p) p:=by
  unfold theta
  exact hasDerivAt_tsum_of_isPreconnected (pairMajor_summable g)
    (pairChart_open G) (pairChart_connected G)
    (fun k y _=>(pairTerm_differentiable g k y).hasDerivAt)
    (fun k y Y=>actual_pair_deriv_bound H Y k) P (allPhase_summable g p (-p)) P

theorem actual_pair_total_deriv_bound {g G p:ℝ}(H:|g| ≤ G)(P:p∈pairChart G):
    ‖deriv (fun x=>theta g x (-x)) p‖ ≤ pairCap g:=by
  rw [(actual_pair_derivative H P).deriv]
  have S:Summable (fun k:ℕ×ℕ=>‖deriv (fun x=>allTerm g x (-x) k) p‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (actual_pair_deriv_bound H P) (pairMajor_summable g)
  exact (norm_tsum_le_tsum_norm S).trans (S.tsum_le_tsum (actual_pair_deriv_bound H P) (pairMajor_summable g))

#print axioms actual_pair_derivative
#print axioms actual_pair_total_deriv_bound
end AdS5CFT4.Perturbative.BES
