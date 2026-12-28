import AdS5CFT4.Gauge.STURCurrentAction
import AdS5CFT4.Gauge.ShearSpectralCausal
import AdS5CFT4.Gauge.STUIncoherentDrude
/-! Conditional finite-density diagonal optical sum rule, convention
of David–Thakur 1207.3912v1 (their G=+iθ[J,J], Reσ_reg=−Im G/ω).
The real Abel identity is proved from the independent causal time
kernel by absolute Fubini. Only the *matching of the full response*
to its static and high-frequency endpoints is supplied as an input;
it does not follow from the local Maxwell source tangent. The
momentum δ term is kept separate from the regular part. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrent
open Real Filter Set MeasureTheory
open AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.STUIncoherent
open scoped Topology

def ultraviolet (Q:Charge)(G:ℝ)(i:Fin 3):ℝ:= -a2 Q i/(16*π*G)
def static (Q:Charge)(G:ℝ)(i:Fin 3):ℝ:=drude Q G i i
def regularAbel (excess:ℝ→ℝ)(q:ℝ):ℝ:=
  ∫ω in Ioi (0:ℝ),Causal.damp (1/q) ω*excess ω
def totalAbel (Q:Charge)(G:ℝ)(i:Fin 3)(excess:ℝ→ℝ)(q:ℝ):ℝ:=
  regularAbel excess q+π*static Q G i/2

theorem original_normalization {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)
    (i:Fin 3): 
    static Q G i=Q i/(16*π*G) ∧
    static Q G i=(boundaryDensity Q 1 G h i)^2/(4*common 1 G*stateEnergy Q 1 h/3) :=by
  constructor
  · unfold static drude
    rw [←pow_two,sq_sqrt (qp i)]
  · unfold static
    rw [drude_weight_match gp hp qp];ring

theorem actual_high_frequency_tangent (Q:Charge)(G q:ℝ)(hq:0<q)(i:Fin 3):
    -responseTangent G (a2 Q i) q=ultraviolet Q G i:=by
  rw [(actual_response hq G (a2 Q i)).2];unfold ultraviolet;ring

/-- A causal representation with one absolute time moment, common
vacuum subtraction, full UV matching, and zero-frequency
static-to-retarded matching are independent analytic inputs.
In these conventions the frequency spectral density in the real
causal kernel is minus the paper's Im G. -/
theorem conditional_regular_sum {Q:Charge}{G:ℝ}(i:Fin 3)
    (thermal excess:ℝ→ℝ){k:ℝ→ℝ}(K:Causal.Kernel k)(contact:ℝ)
    (E:∀q≥0,Causal.eucl k contact q=thermal q)
    (S:∀ω>0,excess ω=Causal.rho k ω/ω)
    (st:thermal 0=static Q G i)
    (uv:Tendsto thermal atTop (𝓝 (ultraviolet Q G i))):
    Tendsto (regularAbel excess) atTop
      (𝓝 (π/2*(ultraviolet Q G i-static Q G i))):=by
  have C:Tendsto thermal atTop (𝓝 contact):=by
    apply (Causal.laplace_infty K contact).1.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with q hq
    exact E q hq
  have V:=tendsto_nhds_unique C uv
  have H:=E 0 le_rfl
  rw [(Causal.laplace_infty K contact).2,st,V] at H
  have J:-(∫t,k t ∂Causal.μ)=ultraviolet Q G i-static Q G i:=by linarith
  have A:=Causal.abel_limit K
  rw [J] at A
  have P:=A.const_mul (π/2)
  apply P.congr
  intro q
  simp only [regularAbel]
  rw [show π/2*(2/π*(∫ω,Causal.damped k (1/q) ω ∂Causal.μ))=
        ∫ω,Causal.damped k (1/q) ω ∂Causal.μ by field_simp [pi_ne_zero] <;>ring]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ω hw
  change Causal.damped k (1/q) ω=Causal.damp (1/q) ω*excess ω
  rw [S ω hw]
  unfold Causal.damped
  ring

theorem conditional_total_sum {Q:Charge}{G:ℝ}(i:Fin 3)
    (excess:ℝ→ℝ)
    (reg:Tendsto (regularAbel excess) atTop
      (𝓝 (π/2*(ultraviolet Q G i-static Q G i)))):
    Tendsto (totalAbel Q G i excess) atTop (𝓝 (π/2*ultraviolet Q G i)):=by
  have P:=reg.add_const (π*static Q G i/2)
  convert P using 1
  · funext q;unfold totalAbel;ring
  · congr 1;ring

/-- If the actual excess is absolutely integrable, remove the Abel
regulator by genuine dominated convergence. No assumption that an
undamped integral exists follows solely from a formal asymptote. -/
theorem undamped {excess:ℝ→ℝ}(H:IntegrableOn excess (Ioi (0:ℝ))):
    Tendsto (regularAbel excess) atTop
      (𝓝 (∫ω in Ioi (0:ℝ),excess ω)):=by
  have M:∀ᶠ q:ℝ in atTop,AEStronglyMeasurable
      (fun ω=>Causal.damp (1/q) ω*excess ω) Causal.μ:=by
    filter_upwards with q
    exact ((show Continuous (Causal.damp (1/q)) by unfold Causal.damp;fun_prop).aestronglyMeasurable.mul H.aestronglyMeasurable)
  have B:∀ᶠ q:ℝ in atTop,∀ᵐ ω ∂Causal.μ,‖Causal.damp (1/q) ω*excess ω‖≤‖excess ω‖:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q qp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hw
    have wp:0<ω:=hw
    unfold Causal.damp
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    apply exp_le_one_iff.mpr
    nlinarith [mul_pos (one_div_pos.mpr qp) wp]
  have P:∀ᵐ ω ∂Causal.μ,Tendsto (fun q:ℝ=>Causal.damp (1/q) ω*excess ω) atTop (𝓝 (excess ω)):=by
    filter_upwards with ω
    unfold Causal.damp
    have J:Tendsto (fun q:ℝ=>-(1/q)*ω) atTop (𝓝 0):=by
      simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).neg.mul_const ω
    simpa using ((Real.continuous_exp.continuousAt.tendsto.comp J).mul_const (excess ω))
  exact tendsto_integral_filter_of_dominated_convergence (μ:=Causal.μ)
    (fun ω=>‖excess ω‖) M B H.norm P

#print axioms original_normalization
#print axioms actual_high_frequency_tangent
#print axioms conditional_regular_sum
#print axioms conditional_total_sum
#print axioms undamped
end AdS5CFT4.Gauge.STURCurrent
