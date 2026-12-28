import AdS5CFT4.Moduli.D3Flux
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Near-horizon geometry of the D3 metric. The positive-radius
Poincaré coordinate change is pulled back on arbitrary tangent vectors.
The throat metric is also the actual blowup limit of the asymptotically
flat solution; simply erasing the additive 1 would not suffice. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix Filter
open scoped Topology BigOperators

abbrev FourTangent := Fin 4 → ℝ
def minkowski4 (v w : FourTangent) : ℝ :=
  ∑ μ, ((if μ=0 then -1 else 1):ℝ) * v μ * w μ

/-- Four parallel, six transverse coordinates in the D3 string-frame input. -/
def d3MetricPair (H : ℝ) (v w : FourTangent) (u V : D3Transverse) : ℝ :=
  (Real.sqrt H)⁻¹ * minkowski4 v w + Real.sqrt H * inner ℝ u V

def radialAngularTangent (r dr : ℝ) (ω : FiveSphere) (u : D3Transverse) : D3Transverse :=
  dr • (ω:D3Transverse) + r • u

def sphereTangent (ω : FiveSphere) (u : D3Transverse) : Prop := inner ℝ (ω:D3Transverse) u = 0

/-- A differentiable curve of actual unit vectors has velocity in the
tangent hyperplane used in the metric pullback. -/
theorem actual_sphere_velocity {γ : ℝ → FiveSphere} {t : ℝ} {u : D3Transverse}
    (h : HasDerivAt (fun s ↦ (γ s:D3Transverse)) u t) : sphereTangent (γ t) u := by
  have e := h.norm_sq
  have c : (fun s ↦ ‖(γ s:D3Transverse)‖ ^ 2) = fun _ : ℝ ↦ 1 := by
    funext s; simp [norm_eq_of_mem_sphere]
  rw [c] at e
  have z := e.unique (hasDerivAt_const t (1:ℝ))
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

theorem radialAngular_pair (r a b : ℝ) (ω : FiveSphere) (u V : D3Transverse)
    (hu : sphereTangent ω u) (hV : sphereTangent ω V) :
    inner ℝ (radialAngularTangent r a ω u) (radialAngularTangent r b ω V) =
      a*b+r^2*inner ℝ u V := by
  have huo : inner ℝ u (ω:D3Transverse) = 0 := (real_inner_comm ..).trans hu
  change inner ℝ (ω:D3Transverse) V = 0 at hV
  simp only [radialAngularTangent,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,hV,huo,
    mul_zero,mul_one,add_zero,zero_add]
  ring

theorem actual_radial_velocity {r : ℝ → ℝ} {γ : ℝ → FiveSphere} {t dr : ℝ} {u : D3Transverse}
    (hr : HasDerivAt r dr t) (hγ : HasDerivAt (fun s ↦ (γ s:D3Transverse)) u t) :
    HasDerivAt (fun s ↦ r s • (γ s:D3Transverse)) (radialAngularTangent (r t) dr (γ t) u) t := by
  convert hr.smul hγ using 1
  · exact add_comm ..

theorem throat_warp_sqrt {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    Real.sqrt (L^4/r^4) = L^2/r^2 := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  ring

def productThroatMetric (L z : ℝ) (v w : FourTangent) (dz dz' : ℝ)
    (u V : D3Transverse) : ℝ :=
  (L^2/z^2)*(minkowski4 v w + dz*dz') + L^2*inner ℝ u V

theorem radial_of_poincare_velocity {L z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun z' : ℝ ↦ L^2/z') (-L^2/z^2) z := by
  simpa [Pi.div_def] using (hasDerivAt_const z (L^2)).div (hasDerivAt_id z) hz.ne'

/-- Actual bivariant metric pullback under r=L²/z. The second summand is
the round S⁵ radius L; the first is the Lorentzian Poincaré AdS₅ metric
with the *same* L. All cross terms are proved zero by tangent orthogonality. -/
theorem D3_throat_is_AdS5_times_S5 {L z : ℝ} (hL : 0 < L) (hz : 0 < z)
    (v w : FourTangent) (dz dz' : ℝ) (ω : FiveSphere) (u V : D3Transverse)
    (hu : sphereTangent ω u) (hV : sphereTangent ω V) :
    d3MetricPair (L^4/(L^2/z)^4) v w
      (radialAngularTangent (L^2/z) ((-L^2/z^2)*dz) ω u)
      (radialAngularTangent (L^2/z) ((-L^2/z^2)*dz') ω V) =
      productThroatMetric L z v w dz dz' u V := by
  rw [d3MetricPair,throat_warp_sqrt hL (by positivity),radialAngular_pair _ _ _ _ _ _ hu hV]
  unfold productThroatMetric
  field_simp
  ring

theorem minkowski4_scale (s : ℝ) (v w : FourTangent) :
    minkowski4 (s • v) (s • w) = s^2 * minkowski4 v w := by
  unfold minkowski4
  simp only [Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem finite_blowup_metric {L r ε : ℝ} (hL : 0 < L) (hr : 0 < r) (hε : 0 < ε)
    (v w : FourTangent) (u V : D3Transverse) :
    d3MetricPair (1+L^4/(ε*r)^4) (ε⁻¹ • v) (ε⁻¹ • w) (ε • u) (ε • V) =
      d3MetricPair (ε^4 + L^4/r^4) v w u V := by
  have hh : Real.sqrt (1+L^4/(ε*r)^4) = Real.sqrt (ε^4 + L^4/r^4) / ε^2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have hpos : 0 < Real.sqrt (ε^4+L^4/r^4) := by positivity
  simp only [d3MetricPair,hh,minkowski4_scale,real_inner_smul_left,real_inner_smul_right]
  field_simp

/-- The genuine scaling limit of the complete asymptotically flat harmonic
function H=1+L⁴/r⁴. ε rescales transverse lengths and inversely rescales the
four worldvolume coordinates. This is local on positive r. -/
theorem actual_D3_near_horizon_limit {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (v w : FourTangent) (u V : D3Transverse) :
    Tendsto (fun ε : ℝ ↦ d3MetricPair (1+L^4/(ε*r)^4)
      (ε⁻¹ • v) (ε⁻¹ • w) (ε • u) (ε • V)) (𝓝[>] 0)
      (𝓝 (d3MetricPair (L^4/r^4) v w u V)) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ d3MetricPair (ε^4+L^4/r^4) v w u V) 0 := by
    unfold d3MetricPair
    fun_prop (disch := positivity)
  have ht := hc.continuousWithinAt (s := Set.Ioi (0:ℝ))
  have he : (fun ε : ℝ ↦ d3MetricPair (1+L^4/(ε*r)^4)
      (ε⁻¹ • v) (ε⁻¹ • w) (ε • u) (ε • V)) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ d3MetricPair (ε^4+L^4/r^4) v w u V) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact finite_blowup_metric hL hr hε v w u V
  simpa using ht.tendsto.congr' he.symm

#print axioms D3_throat_is_AdS5_times_S5
#print axioms actual_D3_near_horizon_limit
end AdS5CFT4.Moduli
