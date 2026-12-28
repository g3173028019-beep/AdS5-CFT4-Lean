import AdS5CFT4.Perturbative.StaticMagnonEllipticTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Actual E derivative, with local uniform integrable domination.
On 0<e<1 the measured integral satisfies E′=(K−E)/(2(1−e)).
The zero-parameter endpoint E(0)=1 is reached by true dominated limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StaticMagnon.Elliptic
open Real Set Filter MeasureTheory
open scoped Topology

theorem Z_bound {e:ℝ}(N:0≤e)(L:e≤1)(q:ℝ):‖Z e q‖≤1:=by
  rw [Real.norm_eq_abs]
  unfold Z
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have H:cos q^2+e*sin q^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr L) (sq_nonneg (sin q)),Real.sin_sq_add_cos_sq q]
  simpa using Real.sqrt_le_sqrt H

theorem E_zero:E 0=1:=by
  unfold E
  have H:(∫q in 0..π/2,Z 0 q)=∫q in 0..π/2,cos q:=by
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le (by positivity:(0:ℝ)≤π/2)] at hq
    have C:0≤cos q:=Real.cos_nonneg_of_mem_Icc ⟨by linarith [hq.1,Real.pi_pos],hq.2⟩
    simp [Z,Real.sqrt_sq C]
  rw [H,integral_cos,Real.sin_pi_div_two,Real.sin_zero,sub_zero]
theorem E_limit:Tendsto E (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have J:∀ᶠ e:ℝ in 𝓝[>] (0:ℝ),e<1:=nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))
  have P:∀ᶠ e:ℝ in 𝓝[>] (0:ℝ),0≤e∧e≤1:=by
    filter_upwards [show ∀ᶠ e:ℝ in 𝓝[>] (0:ℝ),0<e from self_mem_nhdsWithin,J] with e h j
    exact ⟨h.le,j.le⟩
  have L(q:ℝ):Tendsto (fun e=>Z e q) (𝓝[>] (0:ℝ)) (𝓝 (Z 0 q)):=by
    have C:Continuous (fun e:ℝ=>Z e q):=by unfold Z;fun_prop
    exact C.continuousAt.continuousWithinAt
  have H:=MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioc (0:ℝ) (π/2))) (F:=Z) (f:=Z 0)
    (fun _=>(1:ℝ)) (Eventually.of_forall (fun e=>(Z_cont e).aestronglyMeasurable))
    (P.mono (fun e he=>ae_of_all _ (Z_bound he.1 he.2)))
    ((intervalIntegrable_const (a:=0) (b:=π/2) (c:=(1:ℝ))).1)
    (ae_of_all _ L)
  change Tendsto (fun e=>∫q in 0..π/2,Z e q) (𝓝[>] (0:ℝ)) (𝓝 1)
  have Q:Tendsto (fun e=>∫q in 0..π/2,Z e q) (𝓝[>] (0:ℝ)) (𝓝 (E 0)):=by
    simpa only [E,←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤π/2)] using H
  rw [E_zero] at Q
  exact Q

def derivZ(e q:ℝ):ℝ:=sin q^2/(2*Z e q)
theorem Z_deriv {e:ℝ}(P:0<e)(q:ℝ):HasDerivAt (fun x=>Z x q) (derivZ e q) e:=by
  have A:=((hasDerivAt_id e).mul_const (sin q^2)).const_add (cos q^2)
  have B:=A.sqrt (rad_pos P q).ne'
  convert B using 1 <;>first | (funext x;simp [Z]) | (simp [derivZ,Z] <;>ring)
theorem derivZ_cont {e:ℝ}(P:0<e):Continuous (derivZ e):=by
  unfold derivZ
  exact (Real.continuous_sin.pow 2).div (continuous_const.mul (Z_cont e)) (fun q=>mul_ne_zero (by norm_num) (Z_pos P q).ne')
theorem derivZ_bound {m e:ℝ}(P:0<m)(L:m≤1)(H:m<e)(q:ℝ):
    ‖derivZ e q‖≤1/(2*Real.sqrt m):=by
  have Zl:Real.sqrt m≤Z e q:=by
    unfold Z
    apply Real.sqrt_le_sqrt
    have C:=Real.sin_sq_add_cos_sq q
    nlinarith [mul_nonneg (sub_nonneg.mpr L) (sq_nonneg (cos q)),
      mul_nonneg (sub_nonneg.mpr H.le) (sq_nonneg (sin q))]
  have ZP:=Z_pos (P.trans H) q
  unfold derivZ
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _≤1/(2*Z e q):=div_le_div_of_nonneg_right (by nlinarith [Real.sin_sq_add_cos_sq q]) (by positivity)
    _≤_:=one_div_le_one_div_of_le (by positivity) (by linarith)
theorem E_deriv_integral {e:ℝ}(P:0<e)(L:e<1):
    HasDerivAt E (∫q in 0..π/2,derivZ e q) e:=by
  let m:=e/2
  have mP:0<m:=by dsimp [m];positivity
  have mL:m≤1:=by dsimp [m];linarith
  have H:m<e:=by dsimp [m];linarith
  have D:HasDerivAt E (∫q in 0..π/2,derivZ e q) e:=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a:=0) (b:=π/2) (μ:=volume)
      (F:=Z) (F':=derivZ) (s:=Ioi m) (bound:=fun _=>1/(2*Real.sqrt m)) (Ioi_mem_nhds H)
      (Eventually.of_forall (fun x=>(Z_cont x).aestronglyMeasurable))
      ((Z_cont e).intervalIntegrable _ _) (derivZ_cont P).aestronglyMeasurable
      (ae_of_all _ (fun q _ x hx=>derivZ_bound mP mL hx q)) intervalIntegrable_const
      (ae_of_all _ (fun q _ x hx=>Z_deriv (mP.trans hx) q))).2
  exact D
theorem E_deriv {e:ℝ}(P:0<e)(L:e<1):HasDerivAt E ((K e-E e)/(2*(1-e))) e:=by
  have H:=E_deriv_integral P L
  have Q:(∫q in 0..π/2,derivZ e q)=(K e-E e)/(2*(1-e)):=by
    have A:derivZ e=(fun q=>(1/Z e q-Z e q)/(2*(1-e))):=by
      funext q
      unfold derivZ
      field_simp [(Z_pos P q).ne',sub_ne_zero.mpr (ne_of_gt L)]
      rw [Z_sq P]
      nlinarith [Real.sin_sq_add_cos_sq q]
    rw [A,intervalIntegral.integral_div,
      intervalIntegral.integral_sub ((K_cont P).intervalIntegrable _ _) ((Z_cont e).intervalIntegrable _ _)]
    rfl
  rwa [Q] at H

end AdS5CFT4.Perturbative.StaticMagnon.Elliptic
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Elliptic.E_limit
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Elliptic.E_deriv
