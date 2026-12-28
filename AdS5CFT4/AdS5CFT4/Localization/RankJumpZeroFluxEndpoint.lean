import AdS5CFT4.Localization.SommerfeldMoment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! Fluxless D3-D5 planar half-BPS one-point Fourier integral.
The physical circle formula is Komatsu-Wang arXiv:2004.09514
Eq.(3.44),(3.48). Its strong remainder is not uniformly
exponential at the endpoints; the exact half-circle boundary
layer is overwhelmingly algebraic. The following genuine
dominated rescaling is independent of the leading probe limit.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.RankJumpZeroFlux
open Sommerfeld

def edgeCore(L j t:ℝ):ℝ:=cos (j*t/L)*fermi (L*sin (t/L))
def edge(L j t:ℝ):ℝ:=if t ≤ L*π/2 then edgeCore L j t else 0

theorem fermi_continuous:Continuous fermi:=by
  unfold fermi
  fun_prop (disch := intro x;positivity)

theorem fermi_bound(y:ℝ):0≤fermi y ∧ fermi y≤exp (-y):=by
  unfold fermi
  exact ⟨log_nonneg (by linarith [exp_pos (-y)]),by linarith [log_le_sub_one_of_pos (by positivity : 0<1+exp (-y))]⟩

theorem edge_measurable(L j:ℝ):Measurable (edge L j):=by
  unfold edge
  apply Measurable.ite measurableSet_Iic
  · unfold edgeCore fermi
    fun_prop (disch := intro x;positivity)
  · exact measurable_const

theorem edge_bound{L t:ℝ}(H:0<L)(T:0<t)(j:ℝ):|edge L j t|≤exp (-(2/π)*t):=by
  unfold edge
  by_cases A:t ≤ L*π/2
  · rw [if_pos A]
    have Q:0 ≤ t/L:=by positivity
    have R:t/L≤π/2:=(div_le_iff₀ H).mpr (by linarith)
    have B:=mul_le_mul_of_nonneg_left (mul_le_sin Q R) H.le
    have C:(2/π)*t≤L*sin (t/L):=by convert B using 1 <;> field_simp [H.ne',pi_ne_zero] <;>ring
    unfold edgeCore
    rw [abs_mul,abs_of_nonneg (fermi_bound _).1]
    calc
      _≤1*fermi (L*sin (t/L)):=mul_le_mul_of_nonneg_right (abs_cos_le_one _) (fermi_bound _).1
      _≤_:=by
        rw [one_mul]
        exact (fermi_bound _).2.trans (exp_le_exp.mpr (by linarith))
  · rw [if_neg A,abs_zero]
    positivity

theorem scaled_sin_limit(t:ℝ)(T:0<t):
    Tendsto (fun L:ℝ=>L*sin (t/L)) atTop (𝓝 t):=by
  have inv0:Tendsto (fun L:ℝ=>L⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have low:Tendsto (fun L:ℝ=>t-(t^3/6)*(L⁻¹)^2) atTop (𝓝 t):=by
    simpa using tendsto_const_nhds.sub ((inv0.pow 2).const_mul (t^3/6))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L H
    have Q:=mul_le_mul_of_nonneg_left (sin_ge_sub_cube (div_nonneg T.le H.le)) H.le
    convert Q using 1 <;> field_simp [H.ne'] <;> ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L H
    have Q:=mul_le_mul_of_nonneg_left (sin_le (div_nonneg T.le H.le)) H.le
    convert Q using 1 <;> field_simp [H.ne'] <;>ring

theorem edge_point(j t:ℝ)(T:0<t):
    Tendsto (fun L:ℝ=>edge L j t) atTop (𝓝 (fermi t)):=by
  have I:Tendsto (fun L:ℝ=>j*t/L) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have C:=continuous_cos.continuousAt.tendsto.comp I
  have F:=fermi_continuous.continuousAt.tendsto.comp (scaled_sin_limit t T)
  have B:Tendsto (fun L:ℝ=>edgeCore L j t) atTop (𝓝 (fermi t)):=by
    simpa [edgeCore,Function.comp_def] using C.mul F
  apply B.congr'
  filter_upwards [eventually_ge_atTop (2*t/π)] with L V
  have P:t≤L*π/2:=by
    have Q:2*t≤L*π:=(div_le_iff₀ pi_pos).mp V
    linarith
  simp [edge,P]

theorem actual_edge_limit(j:ℝ):
    Tendsto (fun L:ℝ=>∫t in Ioi 0,edge L j t) atTop (𝓝 (π^2/12)):=by
  have H := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi (0:ℝ))) (l:=(atTop:Filter ℝ)) (F:=fun L t=>edge L j t)
    (f:=fermi) (fun t=>exp (-(2/π)*t))
    (Eventually.of_forall (fun L=>(edge_measurable L j).aestronglyMeasurable))
    ?_ (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : (2/π:ℝ)>0)) 0) ?_
  · rwa [fermi_mass] at H
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L P
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact edge_bound P T j
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact edge_point j t T

#print axioms actual_edge_limit
end AdS5CFT4.Localization.RankJumpZeroFlux
