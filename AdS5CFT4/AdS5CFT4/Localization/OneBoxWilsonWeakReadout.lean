import AdS5CFT4.Localization.OneBoxWilsonWeak
import AdS5CFT4.Localization.MassWilsonWeakWard
import Mathlib.Analysis.Calculus.LHopital

/-! Exact first nonconstant scaling jet of the true connected
one-instanton Wilson mass response. Its value is a separate quadratic
local source Ward observable, rather than a fitted finite-rank series.
-/
noncomputable section
open MeasureTheory Real Finset Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.OneBox
open MassLinear MassWilson

local instance (N:ℕ):IsFiniteMeasure (weylMeasure N):=by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero:(1:ℝ)≠0)).1
  apply Integrable.of_integral_ne_zero
  rw [MassLinear.measure_one]
  exact (partition_pos N).ne'

theorem box_weak_actual {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ) :
    boxHessian (N:=N) b t s=-(2/π)*weightedMeas (N:=N) b t 0 s := by
  unfold boxHessian regularHessian weightedMeas
  rw [integral_prod _ (weightedWeak0_i hN b t s),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have E : (∫ u : ℝ,weightedWeak b t 0 s (x,u)) =
      traceCircle b t x*∫u:ℝ,positiveKernel (scaled s x) u := by
    simp only [weightedWeak,ite_true,weak0,jointKernel]
    exact integral_const_mul _ _
  rw [E]
  ring

theorem box_weak_deriv1 {N : ℕ} (hN : 0<N) (b : Bool) (t : ℝ) {s : ℝ}
    (S : s∈Ioo (-1:ℝ) 1) :
    HasDerivAt (boxHessian (N:=N) b t) (-(2/π)*weightedMeas (N:=N) b t 1 s) s := by
  rw [show boxHessian (N:=N) b t=fun r↦ -(2/π)*weightedMeas (N:=N) b t 0 r from
    funext (box_weak_actual hN b t)]
  exact (weightedMeas_first hN b t S).const_mul _

theorem box_weak_second {N : ℕ} (N2 : 2≤N) (b : Bool) (t : ℝ) :
    HasDerivAt (deriv (boxHessian (N:=N) b t))
      (-(1/π)*(∫u:ℝ,Aweight (N-2) u)*
        (∫x:cartan N,traceCircle b t x*MassPairs.pair 2 x ∂weylMeasure N)) 0 := by
  have hN : 0<N := by omega
  have M : (0:ℝ)∈Ioo (-1:ℝ) 1 := by norm_num
  have E : deriv (boxHessian (N:=N) b t)=ᶠ[𝓝 0] (fun s ↦ -(2/π)*deriv (weightedMeas (N:=N) b t 0) s) := by
    filter_upwards [Ioo_mem_nhds M.1 M.2] with r R
    rw [(box_weak_deriv1 hN b t R).deriv,(weightedMeas_first hN b t R).deriv]
  apply (((weightedMeas_second hN b t).const_mul (-(2/π))).congr_of_eventuallyEq E).congr_deriv
  have I : Integrable (weightedWeak (N:=N) b t 2 0) ((weylMeasure N).prod volume) :=
    (weightedMajor_i hN b t).mono' (weightedWeak_meas b t 2 0).aestronglyMeasurable
      (Eventually.of_forall (fun p ↦ (weighted_bounds hN b t p (by norm_num : |(0:ℝ)|≤1)).2))
  unfold weightedMeas
  rw [integral_prod _ I]
  have F(x : cartan N) : (∫u:ℝ,weightedWeak b t 2 0 (x,u)) =
      (∫u:ℝ,Aweight (N-2) u)/2 * (traceCircle b t x*MassPairs.pair 2 x) := by
    simp only [weightedWeak,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
    rw [integral_const_mul,actual_inner_weak2 N2]
    ring
  simp_rw [F,integral_const_mul]
  ring

theorem box_even {N : ℕ} (b : Bool) (t s : ℝ) :
    boxHessian (N:=N) b t (-s)=boxHessian (N:=N) b t s := by
  unfold boxHessian regularHessian
  simp_rw [kernel_scale_even]

theorem box_first_zero {N : ℕ} (hN : 0<N) (b : Bool) (t : ℝ) :
    deriv (boxHessian (N:=N) b t) 0=0 := by
  have D:=box_weak_deriv1 hN b t (show (0:ℝ)∈Ioo (-1:ℝ) 1 by norm_num)
  have D' : HasDerivAt (boxHessian (N:=N) b t) (-(2/π)*weightedMeas (N:=N) b t 1 0) (-(0:ℝ)) := by simpa using D
  have E:=D'.comp 0 (hasDerivAt_neg (0:ℝ))
  simp only [neg_zero,Function.comp_def] at E
  rw [show (fun s:ℝ↦boxHessian (N:=N) b t (-s))=boxHessian (N:=N) b t from funext (box_even b t)] at E
  linarith [D.deriv,E.deriv]

theorem conn_zero {N : ℕ} (hN : 0<N) (b : Bool) (t : ℝ) :
    connectedBox (N:=N) b t 0=0 := by
  have F (r : ℝ) : boxHessian (N:=N) b r 0=regularHessian (0:cartan N)*wilsonDenom (N:=N) b r := by
    unfold boxHessian wilsonDenom
    have E(x : cartan N) : scaled 0 x=0 := by funext i;simp [scaled]
    simp_rw [E,show ∀x:cartan N, traceCircle b r x*regularHessian (0:cartan N)=regularHessian (0:cartan N)*traceCircle b r x by intro;ring,integral_const_mul]
  unfold connectedBox
  rw [F,F,mul_div_cancel_right₀ _ (wilsonDenom_pos hN b t).ne',mul_div_cancel_right₀ _ (wilsonDenom_pos hN b 0).ne',sub_self]

theorem conn_first {N : ℕ} (hN : 0<N) (b : Bool) (t : ℝ) {s : ℝ} (S : s∈Ioo (-1:ℝ) 1) :
    HasDerivAt (connectedBox (N:=N) b t)
      (deriv (boxHessian (N:=N) b t) s/wilsonDenom (N:=N) b t -
        deriv (boxHessian (N:=N) b 0) s/wilsonDenom (N:=N) b 0) s :=
  (((box_weak_deriv1 hN b t S).differentiableAt.hasDerivAt).div_const _).fun_sub
    (((box_weak_deriv1 hN b 0 S).differentiableAt.hasDerivAt).div_const _)

theorem conn_first_zero {N : ℕ} (hN : 0<N) (b : Bool) (t : ℝ) :
    deriv (connectedBox (N:=N) b t) 0=0 := by
  rw [(conn_first hN b t (show (0:ℝ)∈Ioo (-1:ℝ) 1 by norm_num)).deriv,box_first_zero hN b t,box_first_zero hN b 0]
  simp

def weakBoxSecond {N : ℕ} (t : ℝ) : ℝ :=
  -(2*N/π)*(∫u:ℝ,Aweight (N-2) u)*t*deriv (fun r↦log (wilsonSU N r)) t

theorem conn_second_SU {N : ℕ} (N2 : 2≤N) (t : ℝ) :
    HasDerivAt (deriv (connectedBox (N:=N) true t)) (weakBoxSecond (N:=N) t) 0 := by
  have hN : 0<N := by omega
  have M : (0:ℝ)∈Ioo (-1:ℝ) 1 := by norm_num
  have E : deriv (connectedBox (N:=N) true t)=ᶠ[𝓝 0]
      (fun s ↦ deriv (boxHessian (N:=N) true t) s/wilsonDenom (N:=N) true t -
        deriv (boxHessian (N:=N) true 0) s/wilsonDenom (N:=N) true 0) := by
    filter_upwards [Ioo_mem_nhds M.1 M.2] with s S
    exact (conn_first hN true t S).deriv
  have H:=(((box_weak_second N2 true t).div_const (wilsonDenom true t)).fun_sub
    ((box_weak_second N2 true 0).div_const (wilsonDenom true 0))).congr_of_eventuallyEq E
  apply H.congr_deriv
  rw [zero_wilsonDenom hN true]
  simp_rw [zero_traceCircle hN true,one_mul]
  have B:=MassPairs.measured_pair_two hN
  unfold MassPairs.P at B
  have K : (∫x:cartan N,traceCircle true t x*MassPairs.pair 2 x ∂weylMeasure N)/wilsonDenom (N:=N) true t -
      (∫x:cartan N,MassPairs.pair 2 x ∂weylMeasure N)/partition N =
      2*N*t*deriv (fun r↦log (wilsonSU N r)) t := by
    rw [B]
    exact weighted_pair_covariance N2 t
  unfold weakBoxSecond
  linear_combination (-(1/π)*(∫u:ℝ,Aweight (N-2) u))*K

theorem conn_weak_limit_SU {N : ℕ} (N2 : 2≤N) (t : ℝ) :
    Tendsto (fun s ↦ connectedBox (N:=N) true t s/s^2) (𝓝[≠] (0:ℝ))
      (𝓝 (weakBoxSecond (N:=N) t/2)) := by
  have hN : 0<N := by omega
  have H : (0:ℝ)∈Ioo (-1:ℝ) 1 := by norm_num
  have K := (conn_second_SU N2 t).tendsto_slope_zero
  simp only [conn_first_zero hN true t,sub_zero,smul_eq_mul,←div_eq_inv_mul] at K
  have J := K.div_const 2
  apply HasDerivAt.lhopital_zero_nhdsNE (f':=deriv (connectedBox (N:=N) true t)) (g':=fun s:ℝ↦2*s)
  · filter_upwards [(Ioo_mem_nhds H.1 H.2 : Ioo (-1:ℝ) 1∈𝓝 0) |> mem_nhdsWithin_of_mem_nhds] with s S
    exact (conn_first hN true t S).differentiableAt.hasDerivAt
  · exact Eventually.of_forall (fun s↦by
      convert (hasDerivAt_id' s).pow 2 using 1
      simp)
  · filter_upwards [self_mem_nhdsWithin] with s S
    exact mul_ne_zero (by norm_num) S
  · simpa only [conn_zero hN true t] using (conn_first hN true t H).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  · have C : Continuous (fun s : ℝ ↦ s^2) := by fun_prop
    simpa using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  · apply J.congr'
    filter_upwards with s
    rw [div_div,mul_comm s 2,zero_add]

#print axioms conn_second_SU
#print axioms conn_weak_limit_SU
end AdS5CFT4.Localization.OneBox
