import AdS5CFT4.Localization.OneBoxWeakZero
import AdS5CFT4.Localization.MassRadius
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Genuine first-two weak-scale derivatives under the joint physical measure
The common dominating function is a cubic radius polynomial in the
finite-rank Weyl law times the integrable Cauchy kernel in the residue
coordinate. No formal exchange of differentiation and matrix average. -/
noncomputable section
open MeasureTheory Filter Finset Set
open scoped Topology
namespace AdS5CFT4.Localization.OneBox

local instance (N:ℕ):IsFiniteMeasure (weylMeasure N):=by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero:(1:ℝ)≠0)).1
  apply Integrable.of_integral_ne_zero
  rw [MassLinear.measure_one]
  exact (partition_pos N).ne'

theorem profile1_cont:Continuous profile1:=by
  unfold profile1
  exact (continuous_const.mul continuous_id).div ((continuous_const.add (continuous_id.pow 2)).pow 2)
    (fun x↦by change ((1:ℝ)+x^2)^2≠0;positivity)

theorem profile2_cont:Continuous profile2:=by
  unfold profile2
  exact (continuous_const.mul (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))).div
    ((continuous_const.add (continuous_id.pow 2)).pow 3)
    (fun x↦by change ((1:ℝ)+x^2)^3≠0;positivity)

theorem g_cont{N:ℕ}(i:Fin N)(s:ℝ):
    Continuous (fun p:cartan N×ℝ↦g (p.1 i) p.2 s):=
  profile_continuous.comp (show Continuous (fun p:cartan N×ℝ↦p.2-s*p.1 i) by fun_prop)

theorem g1_cont{N:ℕ}(i:Fin N)(s:ℝ):
    Continuous (fun p:cartan N×ℝ↦g1 (p.1 i) p.2 s):=
  ((show Continuous (fun p:cartan N×ℝ↦ -(p.1 i)) by fun_prop).mul
    (profile1_cont.comp (show Continuous (fun p:cartan N×ℝ↦p.2-s*p.1 i) by fun_prop)))

theorem g2_cont{N:ℕ}(i:Fin N)(s:ℝ):
    Continuous (fun p:cartan N×ℝ↦g2 (p.1 i) p.2 s):=
  ((show Continuous (fun p:cartan N×ℝ↦ (p.1 i)^2) by fun_prop).mul
    (profile2_cont.comp (show Continuous (fun p:cartan N×ℝ↦p.2-s*p.1 i) by fun_prop)))

theorem prod_cont{N:ℕ}(T:Finset (Fin N))(s:ℝ):
    Continuous (fun p:cartan N×ℝ↦product p.1 p.2 T s):=
  continuous_finsetProd T (fun i _↦g_cont i s)

theorem prod1_cont{N:ℕ}(T:Finset (Fin N))(s:ℝ):
    Continuous (fun p:cartan N×ℝ↦product1 p.1 p.2 T s):=
  continuous_finsetSum T (fun i _↦(prod_cont (T.erase i) s).mul (g1_cont i s))

theorem weak1_cont{N:ℕ}(s:ℝ):Continuous (weak1 (N:=N) s):=
  (prod1_cont univ s).neg

theorem weak2_cont{N:ℕ}(s:ℝ):Continuous (weak2 (N:=N) s):=
  (continuous_finsetSum univ (fun i _↦((prod1_cont (univ.erase i) s).mul (g1_cont i s)).add
      ((prod_cont (univ.erase i) s).mul (g2_cont i s)))).neg

theorem step_pos(k:ℕ){x:ℝ}(X:0<x):0<MassRadius.step k x:=by
  induction k generalizing x with
  | zero=>simp [MassRadius.step]
  | succ k ih=>exact mul_pos X (ih (by linarith : 0<x+2))

theorem actual_radius_int{N:ℕ}(N0:0<N)(k:ℕ):
    Integrable (fun a:cartan N↦(MassRadius.R a)^k) (weylMeasure N):=by
  apply Integrable.of_integral_ne_zero
  rw [MassRadius.radial_integral]
  exact (mul_pos (step_pos k (by positivity)) (partition_pos N)).ne'

theorem rdom_cubic_int{N:ℕ}(N0:0<N):
    Integrable (fun a:cartan N↦rdom a^3) (weylMeasure N):=by
  have H:=(((integrable_const (μ:=weylMeasure N) (1:ℝ)).add
    ((actual_radius_int N0 1).const_mul 3)).add
    ((actual_radius_int N0 2).const_mul 3)).add (actual_radius_int N0 3)
  apply H.congr
  filter_upwards with a
  unfold rdom MassRadius.R
  simp only [Pi.add_apply]
  ring

def major{N:ℕ}(p:cartan N×ℝ):ℝ:=(N:ℝ)*(8*(N:ℝ)+20)*(rdom p.1)^3*(1+p.2^2)⁻¹

theorem major_int{N:ℕ}(N0:0<N):Integrable (major (N:=N)) ((weylMeasure N).prod volume):=
  ((rdom_cubic_int N0).const_mul ((N:ℝ)*(8*(N:ℝ)+20))).mul_prod integrable_inv_one_add_sq

theorem derivative1_bound{N:ℕ}(p:cartan N×ℝ)(s:ℝ)(S:|s|≤1):
    ‖weak1 s p‖≤major p:=by
  rcases p with ⟨a,u⟩
  rw [Real.norm_eq_abs]
  refine (product1_local a u s S).trans ?_
  have R:=rdom_ge_one a
  have E:(rdom a)^2≤(rdom a)^3:=by nlinarith [mul_nonneg (sq_nonneg (rdom a)) (sub_nonneg.mpr R)]
  unfold major
  dsimp only
  have F:=mul_le_mul_of_nonneg_right E (show 0≤4*(N:ℝ)*(1+u^2)⁻¹ by positivity)
  have H:0≤(rdom a)^3:=by positivity
  nlinarith [F,mul_nonneg (show 0≤(N:ℝ)*(8*N+16) by positivity)
    (mul_nonneg H (show 0≤(1+u^2)⁻¹ by positivity))]

theorem derivative2_bound{N:ℕ}(p:cartan N×ℝ)(s:ℝ)(S:|s|≤1):
    ‖weak2 s p‖≤major p:=by
  rcases p with ⟨a,u⟩
  rw [Real.norm_eq_abs]
  refine (product2_local a u s S).trans ?_
  unfold major
  dsimp only
  have H:0≤(rdom a)^3:=by
    have R:0≤rdom a:=by linarith [rdom_ge_one a]
    positivity
  nlinarith [mul_nonneg (show 0≤(4:ℝ)*N by positivity)
     (mul_nonneg H (show 0≤(1+u^2)⁻¹ by positivity))]

def measured0(N:ℕ)(s:ℝ):ℝ:=∫p:cartan N×ℝ,weak0 s p ∂(weylMeasure N).prod volume
def measured1(N:ℕ)(s:ℝ):ℝ:=∫p:cartan N×ℝ,weak1 s p ∂(weylMeasure N).prod volume

theorem first_measured{N:ℕ}(N0:0<N){s:ℝ}(S:s∈Ioo (-1:ℝ) 1):
    HasDerivAt (measured0 N) (measured1 N s) s:=by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=weak0 (N:=N)) (F':=weak1)
    (Icc_mem_nhds S.1 S.2)
    (Eventually.of_forall fun t↦(joint_cont N t).aestronglyMeasurable)
    (joint_integrable N s) (weak1_cont s).aestronglyMeasurable
    (Eventually.of_forall fun p t T↦derivative1_bound p t (abs_le.mpr T))
    (major_int N0) (Eventually.of_forall fun p t _↦weak_d1 p t)).2

theorem second_measured{N:ℕ}(N0:0<N):
    deriv (deriv (measured0 N)) 0=∫p:cartan N×ℝ,weak2 0 p ∂(weylMeasure N).prod volume:=by
  have S:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have A:deriv (measured0 N)=ᶠ[𝓝 (0:ℝ)] measured1 N:=by
    filter_upwards [Ioo_mem_nhds S.1 S.2] with s J
    exact (first_measured N0 J).deriv
  rw [A.deriv_eq]
  have H:Integrable (weak1 (N:=N) 0) ((weylMeasure N).prod volume):=
    (major_int N0).mono' (weak1_cont 0).aestronglyMeasurable
      (Eventually.of_forall fun p↦derivative1_bound p 0 (by norm_num))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=weak1 (N:=N)) (F':=weak2)
    (Icc_mem_nhds S.1 S.2) (Eventually.of_forall fun t↦(weak1_cont t).aestronglyMeasurable)
    H (weak2_cont 0).aestronglyMeasurable (Eventually.of_forall fun p t T↦derivative2_bound p t (abs_le.mpr T))
    (major_int N0) (Eventually.of_forall fun p t _↦weak_d2 p t)).2.deriv

#print axioms second_measured
end AdS5CFT4.Localization.OneBox
