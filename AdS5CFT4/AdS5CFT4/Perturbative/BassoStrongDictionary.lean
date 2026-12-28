import AdS5CFT4.Perturbative.BassoBesselBounds
import AdS5CFT4.Perturbative.BassoFoldedCharges
import AdS5CFT4.Perturbative.BassoWeakDictionary
/-! # Two independently calculated small-spin slopes
For arbitrary finite twist and positive string tension, the exact Bessel
slope differs from the classical folded-string slope at ν=J/√λ by at
most 1/J. Hence any joint semiclassical sequence J→∞, J/√λ→ν>0 has the
same limit as the genuine three Killing charges of the rotating string.
The estimate is an inequality for first-spin-order data only. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Basso
open Filter Real Set
open scoped Topology
set_option linter.unusedSimpArgs false
def classical (ν:ℝ):=√(1+ν^2)/ν
theorem explicit_classical {L x:ℝ} (LL:0<L) (X:0<x):classical (x/L)=1+h L x/x:=by
  have W:√(1+(x/L)^2)=√(x^2+L^2)/L:=by
    rw [show 1+(x/L)^2=(x^2+L^2)/L^2 by field_simp [LL.ne'];ring,Real.sqrt_div (by positivity),sqrt_sq LL.le]
  unfold classical h;rw [W];field_simp [LL.ne',X.ne'];ring
theorem finite_twist_error {J:ℕ} (j:0<J) {L:ℝ} (LL:0<L):
    0≤classical (J/L)-(1+ratioSlope J L) ∧ classical (J/L)-(1+ratioSlope J L)≤1/J:=by
  have JJ:0<(J:ℝ):=by exact_mod_cast j
  rw [explicit_classical LL JJ,show ratioSlope J L=v J L/J by unfold v ratioSlope;ring]
  have ⟨A,B⟩:=uniform_error J LL
  constructor
  · have W:=div_nonneg A JJ.le;rw [sub_div] at W;linarith
  · have W:=div_le_div_of_nonneg_right B JJ.le;rw [sub_div] at W;linarith

theorem arbitrary_scaling {ν:ℝ} (V:0<ν) (L:ℕ→ℝ) (P:∀ᶠ j in atTop,0<L j)
    (A:Tendsto (fun j:ℕ=>(j:ℝ)/L j) atTop (𝓝 ν)):
    Tendsto (fun j=>1+ratioSlope j (L j)) atTop (𝓝 (classical ν)):=by
  have C:ContinuousAt classical ν:=by unfold classical;fun_prop (disch:=positivity)
  have D:=C.tendsto.comp A
  have B:Tendsto (fun j:ℕ=>classical (j/L j)-(1+ratioSlope j (L j))) atTop (𝓝 0):=by
    apply squeeze_zero' _ _ (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
    · filter_upwards [P,eventually_ge_atTop 1] with j h a;exact (finite_twist_error a h).1
    · filter_upwards [P,eventually_ge_atTop 1] with j h a;exact (finite_twist_error a h).2
  simpa only [Function.comp_apply,sub_sub_cancel,sub_zero] using D.sub B

theorem quantum_classical_match {ν T:ℝ} (V:0<ν) (t:ℝ) (tension:0<T) (L:ℕ→ℝ)
    (P:∀ᶠ j in atTop,0<L j) (A:Tendsto (fun j:ℕ=>(j:ℝ)/L j) atTop (𝓝 ν)):
    Tendsto (fun j=>1+ratioSlope j (L j)) atTop (𝓝 (classical ν)) ∧
    Tendsto (fun q=>(GKP.WithJ.energyN T ν q t-GKP.WithJ.chargeN T ν q t)/GKP.WithJ.spinN T ν q t)
      (𝓝[>] 0) (𝓝 (classical ν)):=
  ⟨arbitrary_scaling V L P A,GKP.WithJ.folded_slope tension V t⟩
end AdS5CFT4.Perturbative.Basso
#print axioms AdS5CFT4.Perturbative.Basso.finite_twist_error
#print axioms AdS5CFT4.Perturbative.Basso.quantum_classical_match
