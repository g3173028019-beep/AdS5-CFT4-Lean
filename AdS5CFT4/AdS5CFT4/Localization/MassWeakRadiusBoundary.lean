import AdS5CFT4.Localization.MassWeakRadius
/-! # Exact behavior at the planar weak-series boundary
For the actual double-semicircle coefficient at |u|=1/4,
the Catalan recurrence and its prefactor combine to make the
positive coefficient with zeta omitted strictly increasing:
B_(k+1)/B_k=(2k+5)^2/[4(k+1)(k+4)]>1. Its initial value is 3/8.
The zeta factor is at least one, so even on the boundary the
actual perturbative series terms do not tend to zero.
-/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.MassWeakSeries
open MassKernel

def edgeTerm(k:ℕ):ℝ:=A k*growth k (1/4)

theorem edgeTerm_pos(k:ℕ):0 < edgeTerm k:=
  mul_pos (lt_of_lt_of_le (by norm_num) (A_lower k)) (growth_pos k (by norm_num))

theorem edgeTerm_zero:edgeTerm 0=3/8:=by
  norm_num [edgeTerm,A_formula,growth,cat,Nat.factorial]

theorem edgeTerm_step(k:ℕ):
    edgeTerm (k+1)=((2*(k:ℝ)+5)^2/(4*(k+1)*(k+4)))*edgeTerm k:=by
  unfold edgeTerm
  rw [A_formula (k+1),A_formula k,growth_step]
  unfold ratio
  push_cast
  field_simp [show (k:ℝ)+1≠0 by positivity,show (k:ℝ)+3≠0 by positivity,
    show (k:ℝ)+4≠0 by positivity] <;>ring

theorem edge_ratio_gt(k:ℕ):1< (2*(k:ℝ)+5)^2/(4*(k+1)*(k+4)):=by
  apply (lt_div_iff₀ (by positivity)).2
  ring_nf <;>norm_num

theorem edgeTerm_lt(k:ℕ):edgeTerm k < edgeTerm (k+1):=by
  rw [edgeTerm_step]
  exact lt_mul_of_one_lt_left (edgeTerm_pos k) (edge_ratio_gt k)

theorem edgeTerm_lower(k:ℕ):(3:ℝ)/8 ≤ edgeTerm k:=by
  induction k with
  | zero=>rw [edgeTerm_zero]
  | succ k ih=>exact ih.trans (edgeTerm_lt k).le

theorem boundary_term_lower(k:ℕ){u:ℝ}(U:|u|=1/4):
    (3:ℝ)/8 ≤ |planarCoeff k u|:=by
  have E:u^2=(1/4:ℝ)^2:=by rw [←sq_abs u,U]
  have G:growth k u=growth k (1/4):=by unfold growth;rw [E]
  rw [exact_term_abs,G]
  apply (edgeTerm_lower k).trans
  unfold edgeTerm
  calc
    _=(A k*1)*growth k (1/4):=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (moment_lower k) (A_nonneg k))
      (growth_pos k (by norm_num)).le

theorem boundary_not_term_zero(u:ℝ)(U:|u|=1/4):
    ¬Tendsto (fun k:ℕ↦planarCoeff k u) atTop (𝓝 0):=by
  intro H
  have T:=H.abs
  have E:∀ᶠk:ℕ in atTop,|planarCoeff k u| < 3/8:=by
    simpa using T.eventually (Iio_mem_nhds (by norm_num:(0:ℝ) < 3/8))
  obtain ⟨K,HK⟩:=eventually_atTop.1 E
  exact (not_lt_of_ge (boundary_term_lower K U)) (HK K le_rfl)

theorem boundary_divergence(u:ℝ)(U:|u|=1/4):¬Summable (fun k↦planarCoeff k u):=
  fun H↦boundary_not_term_zero u U H.tendsto_atTop_zero
#print axioms boundary_term_lower
#print axioms boundary_divergence
end AdS5CFT4.Localization.MassWeakSeries
