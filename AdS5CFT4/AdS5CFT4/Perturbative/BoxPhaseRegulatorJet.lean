import AdS5CFT4.Perturbative.BoxPhaseKernelMoments
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Actual right regulator derivative of the finite geometric
remainder of the Euler box kernel. For a=-ε>0 the weight is
y^a(1-y)^a(1-z)^a after z=1-t. All three log moments are
absolutely integrable, giving a genuine dominated derivative.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BoxPhase
open Real Set Filter MeasureTheory
open scoped Topology
open TwistTwo (pos pos_pos H Z)

def W (p:ℝ×ℝ) := log p.1+log (1-p.1)+log (1-p.2)
def profile (a:ℝ) (p:ℝ×ℝ) := K p*exp (a*W p)
def remainder (a:ℝ) := ∫p,profile a p ∂(μ.prod μ)
def diff (a:ℝ) (p:ℝ×ℝ) := (profile a p-K p)/a

theorem Wneg (p:ℝ×ℝ) (Y:p.1∈Ioo 0 1) (Q:p.2∈Ioo 0 1):W p≤0:=by
  have A:=log_neg Y.1 Y.2
  have B:=log_neg (show 0<1-p.1 by linarith [Y.2]) (show 1-p.1<1 by linarith [Y.1])
  have C:=log_neg (show 0<1-p.2 by linarith [Q.2]) (show 1-p.2<1 by linarith [Q.1])
  unfold W;linarith

theorem profile_meas (a:ℝ):Measurable (profile a):=by unfold profile W K;fun_prop
theorem diff_meas (a:ℝ):Measurable (diff a):=by unfold diff profile W K;fun_prop

theorem profile_L1 {a:ℝ} (A:0≤a):Integrable (profile a) (μ.prod μ):=by
  apply actual_K_L1.mono' (profile_meas a).aestronglyMeasurable
  filter_upwards [pair_domain] with p hp
  have P:=K_pos p hp.1 hp.2
  unfold profile
  rw [Real.norm_of_nonneg (mul_nonneg P.le (exp_pos _).le)]
  exact mul_le_of_le_one_right P.le (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos A (Wneg p hp.1 hp.2)))

theorem Z3pos:0<Z 3:=by
  unfold Z
  exact Summable.tsum_pos (TwistTwo.powers_summable (p:=3) (by decide))
    (fun n=>by positivity [pos_pos n]) 0 (by norm_num [pos])

theorem log_y_K_L1:Integrable (fun p=>-log p.1*K p) (μ.prod μ):=
  Integrable.of_integral_ne_zero (by rw [actual_K_log_y];exact Z3pos.ne')
theorem log_one_K_L1:Integrable (fun p=>-log (1-p.1)*K p) (μ.prod μ):=
  Integrable.of_integral_ne_zero (by rw [actual_K_log_one];positivity [Z3pos])
theorem log_z_K_L1:Integrable (fun p=>-log (1-p.2)*K p) (μ.prod μ):=
  Integrable.of_integral_ne_zero (by rw [actual_K_log_z];positivity [Z3pos])

theorem log_weight_L1:Integrable (fun p=>-(W p)*K p) (μ.prod μ):=by
  apply ((log_y_K_L1.add log_one_K_L1).add log_z_K_L1).congr
  exact Eventually.of_forall (fun p=>by unfold W;dsimp;ring)

theorem actual_log_weight:
    (∫p,W p*K p ∂(μ.prod μ))= -5*Z 3:=by
  have E:(∫p,W p*K p ∂(μ.prod μ))=
    -(∫p,(-log p.1*K p+-log (1-p.1)*K p)+-log (1-p.2)*K p ∂(μ.prod μ)):=by
    rw [←integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p=>by unfold W;ring)
  have A:=integral_add (log_y_K_L1.add log_one_K_L1) log_z_K_L1
  have B:=integral_add log_y_K_L1 log_one_K_L1
  simp only [Pi.add_apply] at A
  rw [E,A,B,actual_K_log_y,actual_K_log_one,actual_K_log_z]
  ring

theorem diff_bound {a:ℝ} (A:0<a) (p:ℝ×ℝ) (Y:p.1∈Ioo 0 1) (Q:p.2∈Ioo 0 1):
    ‖diff a p‖≤ -(W p)*K p:=by
  have P:=K_pos p Y Q
  have V:=Wneg p Y Q
  have E:=exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos A.le V)
  unfold diff profile
  rw [Real.norm_eq_abs,abs_div,abs_of_pos A,abs_of_nonpos (by nlinarith),div_le_iff₀ A]
  have J:=add_one_le_exp (a*W p)
  calc
    _=K p*(1-exp (a*W p)):=by ring
    _≤K p* (-(a*W p)):=mul_le_mul_of_nonneg_left (by linarith) P.le
    _=_:=by ring

theorem diff_point (p:ℝ×ℝ) :
    Tendsto (fun a=>diff a p) (𝓝[>] 0) (𝓝 (W p*K p)):=by
  have A:HasDerivAt (fun a:ℝ=>profile a p) (W p*K p) 0:=by
    have B:=(((hasDerivAt_id (0:ℝ)).mul_const (W p)).exp).const_mul (K p)
    convert B using 1
    · funext t
      rfl
    · simp [mul_comm]
  have E:=A.tendsto_slope
  apply (E.mono_left (show 𝓝[>] (0:ℝ)≤𝓝[≠] (0:ℝ) from
    nhdsWithin_mono _ fun x hx=>ne_of_gt hx)).congr'
  exact Eventually.of_forall (fun a=>by simp [slope,diff,profile,div_eq_mul_inv,mul_comm])

theorem actual_remainder_jet :
    Tendsto (fun a=>(remainder a-Z 2)/a) (𝓝[>] 0) (𝓝 (-5*Z 3)):=by
  have E:=tendsto_integral_filter_of_dominated_convergence (μ:=μ.prod μ)
    (F:=diff) (f:=fun p=>W p*K p) (bound:=fun p=>-(W p)*K p)
    (Eventually.of_forall (fun a=>(diff_meas a).aestronglyMeasurable))
    (by filter_upwards [self_mem_nhdsWithin] with a A
        filter_upwards [pair_domain] with p hp
        exact diff_bound A p hp.1 hp.2)
    log_weight_L1 (ae_of_all _ diff_point)
  rw [actual_log_weight] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  unfold diff remainder
  rw [integral_div,integral_sub (profile_L1 (show 0<a from ha).le) actual_K_L1,actual_K_mass]

#print axioms actual_log_weight
#print axioms actual_remainder_jet
end AdS5CFT4.Perturbative.BoxPhase
