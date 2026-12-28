import AdS5CFT4.Localization.AnnularWilsonCylinder
/-! # Summable positive angular-mode expansion of the actual cylinder
Each exponential angular coefficient is the convergent Taylor series
of Laurent walk coefficients. Its positive mode products sum to the
actual connected Wilson rank limit. This is a genuine exchange of two
positive sums after the uniform rank-tail estimate, not a formal series. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace AdS5CFT4.Localization.Annular

theorem walk_nonnegative(p:ℕ)(d:ℤ):0≤walk p d:=by
  induction p generalizing d with
  | zero => unfold walk;split <;>norm_num
  | succ p ih=>rw [walk];exact add_nonneg (ih _) (ih _)

theorem walk_count_bound(p:ℕ)(d:ℤ):walk p d≤(2:ℝ)^p:=by
  induction p generalizing d with
  | zero => unfold walk;split <;>norm_num
  | succ p ih=>
    rw [walk,pow_succ]
    linarith [ih (d-1),ih (d+1)]

def modeTerm(u:ℝ)(d:ℤ)(p:ℕ):ℝ:=expCoeff u p*walk p d

def modePartial(D:ℕ)(u:ℝ)(d:ℤ):ℝ:=
    (polynomialLaurent D (expCoeff u)).coeff d

def angularMode(u:ℝ)(d:ℤ):ℝ:=∑'p:ℕ,modeTerm u d p

theorem mode_nonnegative{u:ℝ}(U:0≤u)(d:ℤ)(p:ℕ):0≤modeTerm u d p:=
  mul_nonneg (by unfold expCoeff;positivity) (walk_nonnegative p d)

theorem mode_summable{u:ℝ}(U:0≤u)(d:ℤ):Summable (modeTerm u d):=by
  apply (exp_coeff_sum (2*u)).summable.of_nonneg_of_le (mode_nonnegative U d)
  intro p
  unfold modeTerm
  have H:=mul_le_mul_of_nonneg_left (walk_count_bound p d) (show 0≤expCoeff u p by unfold expCoeff;positivity)
  refine H.trans_eq ?_
  unfold expCoeff
  rw [mul_pow]
  ring

theorem mode_partial_eq(D:ℕ)(u:ℝ)(d:ℤ):
    modePartial D u d=∑p∈range D,modeTerm u d p:=by
  unfold modePartial modeTerm
  rw [laurent_poly_coeff]
  simp_rw [walk_coeff]

theorem mode_partial_limit{u:ℝ}(U:0≤u)(d:ℤ):
    Tendsto (fun D:ℕ↦modePartial D u d) atTop (𝓝 (angularMode u d)):=by
  simp_rw [mode_partial_eq]
  exact (mode_summable U d).hasSum.tendsto_sum_nat

theorem mode_partial_bound{u:ℝ}(U:0≤u)(D:ℕ)(d:ℤ):
    0≤modePartial D u d ∧ modePartial D u d≤angularMode u d:=by
  rw [mode_partial_eq,angularMode]
  exact ⟨sum_nonneg (fun p _↦mode_nonnegative U d p),
    (mode_summable U d).sum_le_tsum _ (fun p _↦mode_nonnegative U d p)⟩

theorem angular_mode_nonnegative{u:ℝ}(U:0≤u)(d:ℤ):0≤angularMode u d:=
  tsum_nonneg (mode_nonnegative U d)

def cylinderMode(u v:ℝ)(k:ℕ):ℝ:=
    ((k:ℝ)+1)*angularMode u (k+1:ℕ)*angularMode v (k+1:ℕ)

theorem cylinder_mode_nonnegative{u v:ℝ}(U:0≤u)(V:0≤v)(k:ℕ):0≤cylinderMode u v k:=by
  unfold cylinderMode
  exact mul_nonneg (mul_nonneg (by positivity) (angular_mode_nonnegative U _)) (angular_mode_nonnegative V _)

theorem modes_partial_limit(K:ℕ){u v:ℝ}(U:0≤u)(V:0≤v):
    Tendsto (fun D:ℕ↦∑k∈range K,((k:ℝ)+1)*modePartial D u (k+1:ℕ)*modePartial D v (k+1:ℕ))
      atTop (𝓝 (∑k∈range K,cylinderMode u v k)):=by
  exact tendsto_finsetSum _ (fun k _↦((mode_partial_limit U (k+1:ℕ)).const_mul _).mul (mode_partial_limit V _))

theorem cylinder_partial_lower(K:ℕ){u v:ℝ}(U:0≤u)(V:0≤v):
    (∑k∈range K,cylinderMode u v k)≤cylinderLimit u v:=by
  apply le_of_tendsto_of_tendsto (modes_partial_limit K U V) (cylinder_partial_tendsto U V)
  filter_upwards [eventually_ge_atTop K] with D H
  unfold cylinderPartial
  change (∑k∈range K,((k:ℝ)+1)*modePartial D u (k+1:ℕ)*modePartial D v (k+1:ℕ))≤
      ∑k∈range D,((k:ℝ)+1)*modePartial D u (k+1:ℕ)*modePartial D v (k+1:ℕ)
  apply sum_le_sum_of_subset_of_nonneg (range_mono H)
  intro k _ _
  exact mul_nonneg (mul_nonneg (by positivity) (mode_partial_bound U D _).1) (mode_partial_bound V D _).1

theorem cylinder_mode_summable{u v:ℝ}(U:0≤u)(V:0≤v):Summable (cylinderMode u v):=
  summable_of_sum_range_le (cylinder_mode_nonnegative U V) (fun K↦cylinder_partial_lower K U V)

theorem cylinder_series{u v:ℝ}(U:0≤u)(V:0≤v):
    cylinderLimit u v=∑'k:ℕ,cylinderMode u v k:=by
  have S:=cylinder_mode_summable U V
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto' (cylinder_partial_tendsto U V) tendsto_const_nhds
    intro D
    unfold cylinderPartial
    change (∑k∈range D,((k:ℝ)+1)*modePartial D u (k+1:ℕ)*modePartial D v (k+1:ℕ))≤_
    refine (sum_le_sum (g:=cylinderMode u v) (fun k _↦?_)).trans (S.sum_le_tsum _ (fun k _↦cylinder_mode_nonnegative U V k))
    unfold cylinderMode
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mode_partial_bound U D _).2 (by positivity))
      (mode_partial_bound V D _).2 (mode_partial_bound V D _).1
      (mul_nonneg (by positivity) (angular_mode_nonnegative U _))
  · apply le_of_tendsto_of_tendsto' S.hasSum.tendsto_sum_nat tendsto_const_nhds
    exact fun K↦cylinder_partial_lower K U V

theorem actual_wilson_mode_series{u v:ℝ}(U:0≤u)(V:0≤v):
    Tendsto (fun n:ℕ↦wilsonConnected n u v) atTop
      (𝓝 (∑'k:ℕ,cylinderMode u v k)):=by
  rw [←cylinder_series U V]
  exact actual_wilson_cylinder U V

#print axioms cylinder_mode_summable
#print axioms actual_wilson_mode_series
end AdS5CFT4.Localization.Annular
