import AdS5CFT4.Gauge.TensorMomentumJostOperator
/-! Genuine positive-real-frequency tensor Jost state for every real
spatial momentum. Use the actual oscillatory Volterra law rather
than assume that the open complex half-plane solution has a
boundary limit. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open scoped Topology NNReal
def narrowRealK (k ω:ℝ) (h:0<ω):Band:=narrow (ω/(1+k^2/3)) (by positivity)
def realAffineK (k ω:ℝ) (B:Band) (U:S):S:=affine ω B (weightMap k B*U)
theorem real_contractingK (k:ℝ) {ω:ℝ} (h:0<ω):
    ContractingWith (1/2:ℝ≥0) (realAffineK k ω (narrowRealK k ω h)):=by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro U V
  let B:=narrowRealK k ω h
  change dist (realAffineK k ω B U) (realAffineK k ω B V)≤_
  rw [dist_eq_norm,dist_eq_norm]
  unfold realAffineK
  rw [affine_diff,←mul_sub]
  apply (scatter_norm h B (weightMap k B*(U-V))).trans
  have w:width B≤ω/(1+k^2/3)/100:=narrow_bound (by positivity)
  have p:0<1+k^2/3:=by positivity
  have A:width B*(1+k^2/3)≤ω/100:=by
    have J:=mul_le_mul_of_nonneg_right w p.le
    have E:ω/(1+k^2/3)/100*(1+k^2/3)=ω/100:=by field_simp [p.ne'] <;>ring
    rw [E] at J;exact J
  have D:‖weightMap k B*(U-V)‖≤(1+k^2/3)*‖U-V‖:=(norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (weightMap_norm k B) (norm_nonneg _))
  unfold cap
  calc _≤24*width B*((1+k^2/3)*‖U-V‖)/ω:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left D (by positivity [(width_pos B).le])) h.le
    _=(24*(width B*(1+k^2/3))/ω)*‖U-V‖:=by ring
    _≤_:=by
      have E:24*(width B*(1+k^2/3))/ω≤(1/2:ℝ):=(div_le_iff₀ h).mpr (by linarith)
      exact mul_le_mul_of_nonneg_right E (norm_nonneg _)
def realModeK (k ω:ℝ) (h:0<ω):S:=(real_contractingK k h).fixedPoint
theorem realModeK_law (k:ℝ) {ω:ℝ} (h:0<ω) {t:ℝ} (p:t∈Icc (0:ℝ) 1):
    extn (realModeK k ω h) t=1+scatter ω (narrowRealK k ω h) (weightMap k (narrowRealK k ω h)*realModeK k ω h) t:=by
  let T:Seg:=⟨t,p⟩
  have e:=congrArg (fun U:S=>U T) (real_contractingK k h).fixedPoint_isFixedPt
  change 1+scatter ω (narrowRealK k ω h) (weightMap k (narrowRealK k ω h)*realModeK k ω h) t=realModeK k ω h T at e
  rw [show extn (realModeK k ω h) t=realModeK k ω h T from ext_val _ T];exact e.symm
theorem realModeK_horizon (k:ℝ) {ω:ℝ} (h:0<ω):extn (realModeK k ω h) 1=1:=by
  rw [realModeK_law k h (by norm_num)];simp [scatter,tail_end]
#print axioms real_contractingK
#print axioms realModeK_law
end AdS5CFT4.Gauge.TensorMomentum

