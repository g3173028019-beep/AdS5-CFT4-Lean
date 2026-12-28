import AdS5CFT4.Moduli.D3ClusterProbeNonPairLimit

/-! Nonadditivity has an actual sign in a punctured physical
neighbourhood, not merely a formal polynomial with a mixed term. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Finset Filter Set Real
open scoped Topology BigOperators

theorem true_nonpair_sign {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(reg:∀i,p≠v i)
    {a b:Fin K}(ab:a≠b)(ha:0<m a)(hb:0<m b):
    (∀ᶠ t in 𝓝[≠](0:ℝ),probeMagDiff gs α m v p t<∑i,oneMag gs α m v p i t) ∧
    (∀ᶠ t in 𝓝[≠](0:ℝ),(∑i,oneVel gs α m v p i t)<probeVelDiff gs α m v p t):=by
  have Q:0<gs*crossResidue (stackResidue m v p)/(32*π^3):=
    div_pos (mul_pos gp (actual_stack_cross_positive m v p reg ab ha hb)) (by positivity)
  have S:=actual_non_pair_limits gp ap m v p reg
  have mlim:=S.1 (Iio_mem_nhds (show -gs*crossResidue (stackResidue m v p)/(32*π^3)<0 by rw [neg_mul,neg_div];exact neg_neg_of_pos Q))
  have vlim:=S.2 (Ioi_mem_nhds Q)
  constructor
  · filter_upwards [mlim,self_mem_nhdsWithin] with t ht nz
    change (probeMagDiff gs α m v p t-∑i,oneMag gs α m v p i t)/t^6<0 at ht
    have hpw:0<t^6:=by
      rw [show t^6=(t^3)^2 by ring]
      exact sq_pos_of_ne_zero (pow_ne_zero 3 nz)
    have e:=mul_lt_mul_of_pos_right ht hpw
    rw [div_mul_cancel₀ _ hpw.ne',zero_mul] at e
    linarith
  · filter_upwards [vlim,self_mem_nhdsWithin] with t ht nz
    change 0<(probeVelDiff gs α m v p t-∑i,oneVel gs α m v p i t)/t^6 at ht
    have hpw:0<t^6:=by
      rw [show t^6=(t^3)^2 by ring]
      exact sq_pos_of_ne_zero (pow_ne_zero 3 nz)
    have e:=mul_lt_mul_of_pos_right ht hpw
    rw [div_mul_cancel₀ _ hpw.ne',zero_mul] at e
    linarith

theorem actual_two_stack_cross (w:Fin 2→ℝ):crossResidue w=2*w 0*w 1:=by
  unfold crossResidue
  simp [Fin.sum_univ_two,show (univ:Finset (Fin 2)).erase 0={1} by decide,
    show (univ:Finset (Fin 2)).erase 1={0} by decide]
  ring

#print axioms true_nonpair_sign
#print axioms actual_two_stack_cross
end AdS5CFT4.Moduli.Multi
