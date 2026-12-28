import AdS5CFT4.SUSY.PositiveCrossingRadius
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # Explicit strictly positive functional for all N=4 long blocks
Use the physical unitary positive ρ expansion of the ordinary
diagonal conformal block, with Δ replaced by Δ+4 as in
BRR arXiv:1612.02363 stress-multiplet crossing.
The radial expansion is the explicit external physical input
(Hogervorst--Rychkov arXiv:1303.1111), not a claimed new block
construction. Positivity of the *crossed difference* itself
does not follow just by declaring its terms positive: it is
proved here from the physical positive energy powers and
the exact radial-coordinate bound. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Filter
open scoped Topology

structure RadialRead(β L H:ℝ) where
  coeff:ℕ→ℝ
  nonneg:∀k,0≤coeff k
  primary:0<coeff 0
  low_sum:HasSum (fun k:ℕ=>coeff k*lowR^(β+(k:ℝ))) L
  high_sum:HasSum (fun k:ℕ=>coeff k*highR^(β+(k:ℝ))) H

lemma measured_radial_ratio {β L H:ℝ}(P:RadialRead β L H):
    L≤ratio^β*H:=by
  have Q:lowR^β=ratio^β*highR^β:=by
    rw [ratio,div_rpow low_pos.le high_pos.le,
      div_mul_cancel₀ _ (rpow_pos_of_pos high_pos β).ne']
  have A(k:ℕ):P.coeff k*lowR^(β+(k:ℝ))≤
      ratio^β*(P.coeff k*highR^(β+(k:ℝ))):=by
    rw [rpow_add low_pos,rpow_add high_pos,Q,rpow_natCast,rpow_natCast]
    have T:lowR^k≤highR^k:=pow_le_pow_left₀ low_pos.le low_le_high k
    calc
      _≤P.coeff k*(ratio^β*highR^β)*highR^k:=by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left T (mul_nonneg (P.nonneg k) (mul_nonneg (rpow_nonneg actual_ratio_bound.1.le _) (rpow_nonneg high_pos.le _)))
      _=_:=by ring
  have S:=P.high_sum.mul_left (ratio^β)
  rw [←P.low_sum.tsum_eq,←S.tsum_eq]
  exact P.low_sum.summable.tsum_le_tsum A S.summable

lemma measured_high_lower {β L H:ℝ}(P:RadialRead β L H):
    P.coeff 0*highR^β≤H:=by
  have E:=P.high_sum.summable.le_tsum 0 (fun k _=>mul_nonneg (P.nonneg k) (rpow_nonneg high_pos.le _))
  simpa [P.high_sum.tsum_eq] using E

lemma measured_high_positive {β L H:ℝ}(P:RadialRead β L H):0<H:=
  (mul_pos P.primary (rpow_pos_of_pos high_pos β)).trans_le (measured_high_lower P)

/-- Original crossing v²G_at(u,v)-u²G_at(v,u), with
u=(2/3)²,v=(1/3)² and G_at=u^(-2) g_(Δ+4,ℓ)
(the positive even-spin factor is in the OPE weight). -/
def kernel(L H:ℝ):ℝ:=(1/16)*H-16*L

theorem actual_strict_kernel {β L H:ℝ}(h:6≤β)(P:RadialRead β L H):
    H/80≤kernel L H ∧ 0<kernel L H:=by
  have Hpos:=measured_high_positive P
  have E:=measured_radial_ratio P
  have M:=mul_le_mul_of_nonneg_right (actual_uniform_margin h) Hpos.le
  have A:H/80≤kernel L H:=by unfold kernel;linarith
  exact ⟨A,(div_pos Hpos (by norm_num)).trans_le A⟩

lemma exact_crossing_prefactors (L H:ℝ):
    kernel L H=((1/3:ℝ)^2)^2/(((2/3:ℝ)^2)^2)*H-
      ((2/3:ℝ)^2)^2/(((1/3:ℝ)^2)^2)*L:=by
  norm_num [kernel]

#print axioms measured_radial_ratio
#print axioms actual_strict_kernel
end AdS5CFT4.SUSY.PositiveCrossing
