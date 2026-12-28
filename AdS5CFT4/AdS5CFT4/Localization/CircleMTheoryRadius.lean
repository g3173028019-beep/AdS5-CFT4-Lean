import AdS5CFT4.Localization.CircleD2DBI
import AdS5CFT4.Localization.CircleWilsonHolonomy
/-! # Independent D3→D2→M2 radius/charge dictionary
Inputs: ordinary spacelike T-duality R̃=α'/R,
g_s'=g_s√α'/R, and IIA/M lift R_M=g_s'√α'. The D2 and D3
Maxwell coefficients are independently obtained from actual DBI
limits in CircleD2DBI. We compare the exact field-theory
holonomy / dual photon periods with these radii using the supplied
transverse scalar position convention x=2πα' X. D2 magnetic flux
carries D0 WZ charge and D0 mass is the unit M-circle momentum.
The true R→0 positive limit at fixed g_s,α' unwraps both periods
locally; it is not a proof of interacting M2 or ABJM IR universality.
-/
noncomputable section
open Real Complex Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.CircleMTheoryRadius
open CircleReduction CircleWilsonHolonomy CircleD2DBI

def circumference(R:ℝ):ℝ:=2*Real.pi*R
def dualRadius(α R:ℝ):ℝ:=α/R
def dualString(gs α R:ℝ):ℝ:=gs*Real.sqrt α/R
def MRadius(gs α R:ℝ):ℝ:=dualString gs α R*Real.sqrt α
def e3(gs R:ℝ):ℝ:=reducedCoupling (e4 gs) (circumference R)
theorem actual_e3{R:ℝ}(R0:R≠0)(gs:ℝ):e3 gs R=gs/R:=by
  unfold e3 reducedCoupling e4 circumference
  field_simp [Real.pi_ne_zero,R0]
theorem dual_D2_coupling{gs α R:ℝ}(G:0<gs)(A:0<α)(R0:0<R):
    e3 gs R=eD2 (dualString gs α R) α:=by
  rw [actual_e3 R0.ne']
  unfold eD2 dualString
  field_simp [R0.ne',(Real.sqrt_pos.mpr A).ne']
theorem m_radius{α:ℝ}(A:0≤α)(gs R:ℝ):MRadius gs α R=gs*α/R:=by
  unfold MRadius dualString
  rw [div_mul_eq_mul_div,mul_assoc,←sq,Real.sq_sqrt A]
theorem ratio{gs α R:ℝ}(A:0<α)(R0:0<R):
    MRadius gs α R/dualRadius α R=gs:=by
  rw [m_radius A.le];unfold dualRadius
  field_simp [A.ne',R0.ne']
def physical7(α a:ℝ):ℝ:=2*Real.pi*α*a
def physical8(gs α R σ:ℝ):ℝ:=α*e3 gs R*σ
theorem true_wilson_radius{α R:ℝ}(A:0<α)(R0:0<R)(a:ℝ)(n:ℤ):
    physical7 α (a+shift (circumference R) n)-physical7 α a=
      2*Real.pi*dualRadius α R*n:=by
  unfold physical7 shift circumference dualRadius
  field_simp [R0.ne',Real.pi_ne_zero]
  <;>ring
theorem true_dual_radius{α R:ℝ}(A:0<α)(R0:0<R)(gs σ:ℝ)(n:ℤ):
    physical8 gs α R (σ+2*Real.pi*n)-physical8 gs α R σ=
      2*Real.pi*MRadius gs α R*n:=by
  unfold physical8
  rw [actual_e3 R0.ne',m_radius A.le]
  ring

def μ2(α:ℝ):ℝ:=1/((2*Real.pi)^2*α*Real.sqrt α)
def μ0(α:ℝ):ℝ:=(Real.sqrt α)⁻¹
theorem D0_WZ_charge{α:ℝ}(A:0<α)(n:ℤ):μ2 α*(2*Real.pi*α)*flux n=n*μ0 α:=by
  unfold μ2 μ0 flux
  field_simp [Real.pi_ne_zero,A.ne',(Real.sqrt_pos.mpr A).ne']
  <;>ring
def d0Mass(gs α:ℝ):ℝ:=μ0 α/gs
theorem D0_KK_mass{gs α R:ℝ}(G:0<gs)(A:0<α)(R0:0<R):
    d0Mass (dualString gs α R) α=(MRadius gs α R)⁻¹:=by
  unfold d0Mass μ0 MRadius
  rw [mul_inv]
  ring

theorem dual_decompactification{α:ℝ}(A:0<α):
    Tendsto (dualRadius α) (𝓝[>] (0:ℝ)) atTop:=by
  change Tendsto (fun R:ℝ↦α/R) _ _
  simp_rw [div_eq_mul_inv]
  exact (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).const_mul_atTop A
theorem M_decompactification{gs α:ℝ}(G:0<gs)(A:0<α):
    Tendsto (MRadius gs α) (𝓝[>] (0:ℝ)) atTop:=by
  rw [show MRadius gs α=(fun R:ℝ↦(gs*α)*R⁻¹) by funext R;rw [m_radius A.le,div_eq_mul_inv]]
  exact (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).const_mul_atTop (mul_pos G A)
/-- Distinct lifts cannot be period-equivalent within a bounded
physical coordinate window once the circle is large enough. -/
theorem no_wrap{R M x y:ℝ}(R0:0<R)(H:2*M<2*Real.pi*R)
    (X:|x|≤M)(Y:|y|≤M){n:ℤ}(E:x-y=2*Real.pi*R*n):x=y:=by
  by_cases N:n=0
  · simp [N] at E;linarith
  have I:1≤|(n:ℝ)|:=by
    rcases lt_or_gt_of_ne N with h|h
    · have H:n≤(-1:ℤ):=by omega
      have Q:(n:ℝ)≤(-1:ℝ):=by exact_mod_cast H
      rw [abs_of_nonpos (by linarith : (n:ℝ)≤0)];linarith
    · have H:(1:ℤ)≤n:=by omega
      have Q:(1:ℝ)≤(n:ℝ):=by exact_mod_cast H
      rw [abs_of_nonneg (by linarith : 0≤(n:ℝ))];linarith
  have B:|x-y|≤2*M:=by linarith [abs_sub x y]
  rw [E,abs_mul,abs_of_nonneg (by positivity:0≤2*Real.pi*R)] at B
  nlinarith only [B,H,mul_nonneg (sub_nonneg.mpr I) (show 0≤2*Real.pi*R by positivity)]
theorem both_local_windows{gs α:ℝ}(G:0<gs)(A:0<α)(M:ℝ)(M0:0≤M):
    ∀ᶠR in 𝓝[>] (0:ℝ),
      (∀x y:ℝ,|x|≤M→|y|≤M→(∃n:ℤ,x-y=2*Real.pi*dualRadius α R*n)→x=y)∧
      (∀x y:ℝ,|x|≤M→|y|≤M→(∃n:ℤ,x-y=2*Real.pi*MRadius gs α R*n)→x=y):=by
  have L:=((dual_decompactification A).const_mul_atTop (show 0<2*Real.pi by positivity)).eventually_gt_atTop (2*M)
  have K:=((M_decompactification G A).const_mul_atTop (show 0<2*Real.pi by positivity)).eventually_gt_atTop (2*M)
  filter_upwards [L,K,self_mem_nhdsWithin] with R L K R0
  change 0<R at R0
  constructor
  · intro x y X Y E;obtain ⟨n,N⟩:=E
    exact no_wrap (div_pos A R0) L X Y N
  · intro x y X Y E;obtain ⟨n,N⟩:=E
    have P:0<MRadius gs α R:=by rw [m_radius A.le];positivity
    exact no_wrap P K X Y N

#print axioms dual_D2_coupling
#print axioms true_wilson_radius
#print axioms true_dual_radius
#print axioms D0_WZ_charge
#print axioms D0_KK_mass
#print axioms both_local_windows
end AdS5CFT4.Localization.CircleMTheoryRadius
