import AdS5CFT4.Localization.MassWeakRadius
import Mathlib.Analysis.Calculus.Taylor
/-! # Genuine finite Taylor remainder on the entire positive axis
Unlike the convergent planar series, finite-color unbounded
Gaussian integration only allows fixed-order error bounds.
Taylor's actual Lagrange theorem supplies this global bound.
-/
noncomputable section
open Real Filter Finset Set
open scoped Topology
namespace AdS5CFT4.Localization.MassWeakSeries

def invPow(m:ℕ)(r:ℝ):ℝ:=((1+r)^(m+1))⁻¹
def jetC(m k:ℕ):ℝ:=(-1)^k*((m+k).factorial:ℝ)/(m.factorial:ℝ)
def invJet(m k:ℕ)(r:ℝ):ℝ:=jetC m k*invPow (m+k) r

theorem invPow_diff(m:ℕ){r:ℝ}(R:-1<r):
    HasDerivAt (invPow m) (-(m+1:ℝ)*invPow (m+1) r) r:=by
  unfold invPow
  have H:1+r≠0:=by linarith
  convert (((((hasDerivAt_const r (1:ℝ)).add (hasDerivAt_id' r)).pow (m+1))).inv (pow_ne_zero _ H)) using 1
  simp only [zero_add,Pi.pow_apply,id_eq,mul_one,Nat.succ_sub_one]
  simp only [Pi.add_apply,pow_succ]
  push_cast;field_simp [H] <;>ring
theorem invJet_diff(m k:ℕ){r:ℝ}(R:-1<r):
    HasDerivAt (invJet m k) (invJet m (k+1) r) r:=by
  unfold invJet
  convert (invPow_diff (m+k) R).const_mul (jetC m k) using 1
  unfold jetC
  rw [show m+(k+1)=m+k+1 by omega,Nat.factorial_succ (m+k),pow_succ]
  push_cast;ring
theorem actual_jet(m k:ℕ){r:ℝ}(R:-1<r):iteratedDeriv k (invPow m) r=invJet m k r:=by
  induction k generalizing r with
  | zero => simp [invJet,jetC,show (m.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero m]
  | succ k IH=>
    rw [iteratedDeriv_succ]
    have E:iteratedDeriv k (invPow m)=ᶠ[𝓝 r] invJet m k:=by
      filter_upwards [Ioi_mem_nhds R] with a A
      exact IH A
    rw [E.deriv_eq,(invJet_diff m k R).deriv]

theorem invPow_smooth(m k:ℕ){r:ℝ}(R:-1<r):ContDiffAt ℝ k (invPow m) r:=by
  unfold invPow
  apply (show ContDiffAt ℝ k (fun x:ℝ↦(1+x)^(m+1)) r by fun_prop).inv
  exact pow_ne_zero _ (by linarith)
theorem jet_choose(m k:ℕ):jetC m k/(k.factorial:ℝ)=(-1)^k*((m+k).choose m:ℝ):=by
  have E:=choose_fact (m+k) m (by omega)
  rw [show m+k-m=k by omega] at E
  unfold jetC
  field_simp [show (m.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero m,
    show (k.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero k]
  rw [←E];ring

def polyTaylor(m n:ℕ)(r:ℝ):ℝ:=∑k∈range (n+1),(-1)^k*((m+k).choose m:ℝ)*r^k

theorem actual_taylor(m n:ℕ){r:ℝ}(R:0<r):
    taylorWithinEval (invPow m) n (uIcc 0 r) 0 r=polyTaylor m n r:=by
  rw [taylor_within_apply,polyTaylor]
  apply sum_congr rfl
  intro k _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (ne_of_lt R)) (invPow_smooth m k (by norm_num))
    (by rw [uIcc_of_le R.le];exact ⟨le_rfl,R.le⟩),actual_jet m k (by norm_num)]
  unfold invJet invPow
  norm_num [smul_eq_mul]
  calc
    _=(jetC m k/(k.factorial:ℝ))*r^k:=by ring
    _=_:=by rw [jet_choose]

theorem jet_norm(m k:ℕ){r:ℝ}(R:0≤r):
    |invJet m k r|/(k.factorial:ℝ)≤((m+k).choose m:ℝ):=by
  have P:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have F:0 ≤ invPow (m+k) r:=by unfold invPow;positivity
  have G:invPow (m+k) r≤ 1:=by
    unfold invPow;apply inv_le_one_of_one_le₀;exact one_le_pow₀ (by linarith)
  rw [invJet,abs_mul,abs_of_nonneg F]
  calc
    _≤|jetC m k|/k.factorial:=div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left G (abs_nonneg (jetC m k))]) P.le
    _=|jetC m k/(k.factorial:ℝ)|:=by rw [abs_div,abs_of_pos P]
    _=_:=by rw [jet_choose,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity)]

theorem taylor_error(m n:ℕ){r:ℝ}(R:0≤r):
    |invPow m r-polyTaylor m n r|≤((m+n+1).choose m:ℝ)*r^(n+1):=by
  rcases R.eq_or_lt with E|R
  · subst r
    conv_lhs => rw [polyTaylor,sum_range_succ']
    simp [invPow,pow_succ]
  have D:ContDiffOn ℝ (n+1:ℕ) (invPow m) (uIcc 0 r):=by
    intro a A
    rw [uIcc_of_le R.le] at A
    exact (invPow_smooth m (n+1) (by linarith [A.1])).contDiffWithinAt
  obtain ⟨a,A,E⟩:=taylor_mean_remainder_lagrange_iteratedDeriv (ne_of_lt R) D
  rw [uIoo_of_le R.le] at A
  rw [actual_taylor m n R,actual_jet m (n+1) (by linarith [A.1]),sub_zero] at E
  rw [E,abs_div,abs_mul,abs_of_nonneg (pow_nonneg R.le _),abs_of_pos (show 0<((n+1).factorial:ℝ) by exact_mod_cast Nat.factorial_pos (n+1))]
  calc
    _=(|invJet m (n+1) a|/((n+1).factorial:ℝ))*r^(n+1):=by ring
    _≤_:=by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg R.le _)
      exact jet_norm m (n+1) A.1.le
#print axioms actual_jet
#print axioms taylor_error
end AdS5CFT4.Localization.MassWeakSeries
