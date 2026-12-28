import AdS5CFT4.Gauge.FluidHorizonOptical
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Raise the true optical tensor by the actual induced spatial metric,
including an arbitrary first-order spatial correction. The inverse
has a genuine continuous limit, so the normalized optical operator's
leading coefficient is the independently computed fluid shear. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidHorizon
open Real Filter Matrix
open scoped Topology BigOperators
def hmat(H ε:ℝ)(C0:Sp→Sp→ℝ):Matrix Sp Sp ℝ:=fun i j=>H^2*delta i j+ε*C0 i j
def mixedOptical(H ε:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(C:Ax→Sp→Sp→ℝ→ℝ)(C0:Sp→Sp→ℝ)(i j:Sp):ℝ:=
    ∑k:Sp,(hmat H ε C0)⁻¹ i k*optical H ε B M C k j
theorem hmat_zero(H:ℝ)(C0:Sp→Sp→ℝ):hmat H 0 C0=H^2 • (1:Matrix Sp Sp ℝ):=by
  ext i j
  simp [hmat,delta,Matrix.one_apply]
theorem hmat_inv_zero {H:ℝ}(hp:0<H)(C0:Sp→Sp→ℝ):
    (hmat H 0 C0)⁻¹=(H^2)⁻¹ • (1:Matrix Sp Sp ℝ):=by
  rw [hmat_zero]
  apply Matrix.inv_eq_right_inv
  rw [smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hp.ne'),one_smul]
theorem hmat_inv_cont {H:ℝ}(hp:0<H)(C0:Sp→Sp→ℝ):
    ContinuousAt (fun ε:ℝ=>(hmat H ε C0)⁻¹) 0:=by
  have M:Continuous (fun ε:ℝ=>hmat H ε C0):=by unfold hmat;fun_prop
  have D:(hmat H 0 C0).det≠0:=by
    rw [hmat_zero,det_smul,det_one]
    positivity
  exact (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ D)).comp M.continuousAt
theorem normalized_optical_limit(H:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(C:Ax→Sp→Sp→ℝ→ℝ)(C0:Sp→Sp→ℝ)
    (CD:Ax→Sp→Sp→ℝ)(D:∀μ i j,HasDerivAt (C μ i j) (CD μ i j) 0)(E:∀i j,C 0 i j 0=C0 i j)(i j:Sp):
    Tendsto (fun ε=>optical H ε B M C i j/ε) (𝓝[≠] (0:ℝ)) (𝓝 (firstOptical H B M i j)):=by
  have F:ContinuousAt (fun ε:ℝ=>firstOptical H B M i j+ε*remainder C0 CD M i j) 0:=by fun_prop
  have T:=F.tendsto.mono_left (show (𝓝[≠] (0:ℝ))≤𝓝 0 from nhdsWithin_le_nhds)
  have U:firstOptical H B M i j+0*remainder C0 CD M i j=firstOptical H B M i j:=by ring
  rw [U] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have E0:ε≠0:=hε
  rw [actual_optical_expansion H ε B M C C0 CD D E]
  field_simp [E0] <;>ring
theorem actual_raised_shear {H A:ℝ}(hp:0<H)(ap:0<A)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(C:Ax→Sp→Sp→ℝ→ℝ)(C0:Sp→Sp→ℝ)
    (CD:Ax→Sp→Sp→ℝ)(D:∀μ i j,HasDerivAt (C μ i j) (CD μ i j) 0)(E:∀i j,C 0 i j 0=C0 i j)
    (I:∀j:Ax,stressDiv H A B M j=0)(i j:Sp):
    Tendsto (fun ε=>mixedOptical H ε B M C C0 i j/ε) (𝓝[≠] (0:ℝ)) (𝓝 (shear M i j)):=by
  have V:=hmat_inv_cont hp C0
  have T(k:Sp):Tendsto (fun ε=>(hmat H ε C0)⁻¹ i k*(optical H ε B M C k j/ε)) (𝓝[≠] (0:ℝ))
      (𝓝 ((hmat H 0 C0)⁻¹ i k*firstOptical H B M k j)):=by
    have Q:ContinuousAt (fun ε:ℝ=>(hmat H ε C0)⁻¹ i k) 0:=(continuousAt_pi.mp ((continuousAt_pi.mp V) i)) k
    exact (Q.tendsto.mono_left nhdsWithin_le_nhds).mul (normalized_optical_limit H B M C C0 CD D E k j)
  have S:=tendsto_finsetSum Finset.univ (fun k _=>T k)
  have F:(∑k:Sp,(hmat H 0 C0)⁻¹ i k*firstOptical H B M k j)=shear M i j:=by
    rw [hmat_inv_zero hp C0]
    simp_rw [(physical_first_shear hp ap B M I).2,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    fin_cases i <;>norm_num [Fin.sum_univ_succ] <;>field_simp [hp.ne']
  rw [F] at S
  apply S.congr (fun ε=>?_)
  unfold mixedOptical
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring
#print axioms actual_raised_shear
end AdS5CFT4.Gauge.FluidHorizon
