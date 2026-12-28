import AdS5CFT4.Gauge.SphereShapeLogWindow
import AdS5CFT4.Gauge.DirectStressDictionary
/-! Normalized Mezei spherical entanglement shape coefficient in
four dimensions. The actual Taylor coefficient is one half of
the original graph Hessian, and entropy factor is 1/(4G₅).
With log(1/ε) convention the universal term is negative. The
positive coefficient multiplying log ε is π³ C_T/160 times
(ℓ−1)ℓ(ℓ+1)(ℓ+2), agreeing with the independently normalized
stress tensor. No assumption of full non-linear extremal-area
existence or global RT minimization is used. Compare Faulkner–
Leigh–Parrikar arXiv:1511.05179 §4.2, Mezei arXiv:1411.7011. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereShape
open Real Filter MeasureTheory
open scoped Topology

def param(ℓ:ℕ):ℝ:=((ℓ:ℝ)-1)/2
def shapeWeight(ℓ:ℕ):ℝ:=((ℓ:ℝ)-1)*(ℓ:ℝ)*((ℓ:ℝ)+1)*((ℓ:ℝ)+2)
lemma param_valid {ℓ:ℕ}(hℓ:2≤ℓ):1/2≤param ℓ:=by
  have E:(2:ℝ)≤ℓ:=by exact_mod_cast hℓ
  unfold param
  linarith
lemma eigen_product(ℓ:ℕ):eigenvalue (param ℓ)*(eigenvalue (param ℓ)-2)=shapeWeight ℓ:=by
  unfold eigenvalue param shapeWeight
  ring
def entropyWindow(L G Q:ℝ)(ℓ:ℕ)(ε:ℝ):ℝ:=
   L^3/(8*G)*(∫z in ε..Q*ε,rawSub (param ℓ) z)
theorem physical_shape_log {Q:ℝ}(hq:1<Q)(L G:ℝ){ℓ:ℕ}(hℓ:2≤ℓ):
    Tendsto (entropyWindow L G Q ℓ) (𝓝[>] (0:ℝ))
      (𝓝 (-(L^3/(32*G))*shapeWeight ℓ*log Q)):=by
  have H:=(actual_sphere_log (param_valid hℓ) hq).const_mul (L^3/(8*G))
  rw [eigen_product] at H
  convert H using 1
  · rfl
  · ring

/-- The independently measured TT source normalization is the
only correlator dictionary input here; it was not inferred from shape. -/
theorem measured_CT_shape {L G Q:ℝ}(hL:0<L)(hG:0<G)(hq:1<Q){ℓ:ℕ}(hℓ:2≤ℓ)
    (C t u:ℝ)(sep:0<t^2+u^2)
    (dict:Tendsto (fun z=>DirectStress.normalGenerating L G z t u) (𝓝[>] 0)
      (𝓝 (∫p:ℝ×ℝ, TT.stressKernel C (ShearPlane.position t u p) 1 2 1 2))):
    Tendsto (entropyWindow L G Q ℓ) (𝓝[>] (0:ℝ))
      (𝓝 (-(π^3*C/160)*shapeWeight ℓ*log Q)):=by
  have A:=DirectStress.identify_CT hL hG C t u sep dict
  subst C
  convert physical_shape_log hq L G hℓ using 1
  field_simp [pi_ne_zero,hG.ne']
  ring

theorem physical_D3_shape {gs α L G10 G5 r Q:ℝ}(hg:0<gs)(hα:0<α)
    (hl:0<L)(h10:0<G10)(h5:0<G5)(hr:0<r)(hq:1<Q)
    (N:ℕ)(quantized:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(reduced:Moduli.EHZeroModeMatches L G10 G5)
    {ℓ:ℕ}(hℓ:2≤ℓ):
    Tendsto (entropyWindow L G5 Q ℓ) (𝓝[>] (0:ℝ))
      (𝓝 (-((N:ℝ)^2/(16*π))*shapeWeight ℓ*log Q)):=by
  have A:=Moduli.D3_five_newton_factor hg hα hl h10 h5 hr N quantized iib reduced
  have E:L^3/(32*G5)=(N:ℝ)^2/(16*π):=by
    field_simp [pi_ne_zero,h5.ne'] at A ⊢
    linear_combination 4*A
  simpa [E] using physical_shape_log hq L G5 hℓ

theorem zero_shape_modes:shapeWeight 0=0 ∧ shapeWeight 1=0:=by norm_num [shapeWeight]
theorem positive_shape_modes {ℓ:ℕ}(hℓ:2≤ℓ):0<shapeWeight ℓ:=by
  have E:(2:ℝ)≤ℓ:=by exact_mod_cast hℓ
  unfold shapeWeight
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

#print axioms measured_CT_shape
#print axioms physical_D3_shape
#print axioms positive_shape_modes
end AdS5CFT4.Gauge.SphereShape
