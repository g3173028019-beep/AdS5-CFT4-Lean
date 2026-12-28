import AdS5CFT4.Moduli.AcceleratedPairGeometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! The physical Poincare worldsheet is the open conformal strip
−π/2<τ,σ<π/2, not the entire temporal universal cover of global
AdS2. Future causal paths cannot cross its two boundary worldlines
during finite boundary coordinate time. This is a causal estimate
for arbitrary differentiable paths, not just selected null rays. -/
noncomputable section
namespace AdS5CFT4.Moduli.AcceleratedPair
open Real Set Matrix
def tangentNorm(L b τ σ u v:ℝ):ℝ:=
 gram L b τ σ 0 0*u^2+2*gram L b τ σ 0 1*u*v+gram L b τ σ 1 1*v^2
theorem actual_tangent_norm{L b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)(u v:ℝ):
 tangentNorm L b τ σ u v=L^2/(cos σ)^2*(v^2-u^2):=by
 unfold tangentNorm
 rw [actual_induced L b τ σ hb hτ hσ]
 simp
 ring
theorem actual_causal_slopes{L b τ σ u v:ℝ}(hL:0<L)(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)
 (future:0≤u)(causal:tangentNorm L b τ σ u v≤0):
 |v|≤u:=by
 rw [actual_tangent_norm hb hτ hσ] at causal
 have A:0<L^2/(cos σ)^2:=div_pos (sq_pos_of_pos hL) (sq_pos_of_pos (cos_patch hσ))
 have D:v^2-u^2≤0:=nonpos_of_mul_nonpos_right causal A
 have E:|v|^2≤u^2:=by rw [sq_abs];linarith
 exact (sq_le_sq₀ (abs_nonneg _) future).mp E
theorem no_causal_left_to_right{a b L B:ℝ}(ab:a≤b)(hL:0<L)(hB:0<B)
 (τ σ u v:ℝ→ℝ)(hτ:ContinuousOn τ (Icc a b))(hσ:ContinuousOn σ (Icc a b))
 (τjet:∀s∈Ioo a b,HasDerivAt τ (u s) s)(σjet:∀s∈Ioo a b,HasDerivAt σ (v s) s)
 (inside:∀s∈Ioo a b,τ s∈patch ∧ σ s∈patch)
 (future:∀s∈Ioo a b,0≤u s)
 (causal:∀s∈Ioo a b,tangentNorm L B (τ s) (σ s) (u s) (v s)≤0)
 (ta:τ a∈patch)(tb:τ b∈patch)(sa:σ a= -(π/2))(sb:σ b=π/2):False:=by
 have H:MonotoneOn (fun s=>τ s-σ s) (Icc a b):=by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hτ.sub hσ)
  · intro s hs
    rw [interior_Icc] at hs
    exact ((τjet s hs).sub (σjet s hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    rw [((τjet s hs).sub (σjet s hs)).deriv]
    have C:=actual_causal_slopes hL hB (inside s hs).1 (inside s hs).2 (future s hs) (causal s hs)
    linarith [le_abs_self (v s)]
 have D:=H ⟨le_rfl,ab⟩ ⟨ab,le_rfl⟩ ab
 change τ a-σ a≤τ b-σ b at D
 rw [sa,sb] at D
 exact (not_le_of_gt (sub_lt_sub tb.2 ta.1)) (by linarith)
theorem no_causal_right_to_left{a b L B:ℝ}(ab:a≤b)(hL:0<L)(hB:0<B)
 (τ σ u v:ℝ→ℝ)(hτ:ContinuousOn τ (Icc a b))(hσ:ContinuousOn σ (Icc a b))
 (τjet:∀s∈Ioo a b,HasDerivAt τ (u s) s)(σjet:∀s∈Ioo a b,HasDerivAt σ (v s) s)
 (inside:∀s∈Ioo a b,τ s∈patch ∧ σ s∈patch)
 (future:∀s∈Ioo a b,0≤u s)
 (causal:∀s∈Ioo a b,tangentNorm L B (τ s) (σ s) (u s) (v s)≤0)
 (ta:τ a∈patch)(tb:τ b∈patch)(sa:σ a=π/2)(sb:σ b= -(π/2)):False:=by
 have H:MonotoneOn (fun s=>τ s+σ s) (Icc a b):=by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hτ.add hσ)
  · intro s hs
    rw [interior_Icc] at hs
    exact ((τjet s hs).add (σjet s hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    rw [((τjet s hs).add (σjet s hs)).deriv]
    have C:=actual_causal_slopes hL hB (inside s hs).1 (inside s hs).2 (future s hs) (causal s hs)
    linarith [neg_le_abs (v s)]
 have D:=H ⟨le_rfl,ab⟩ ⟨ab,le_rfl⟩ ab
 change τ a+σ a≤τ b+σ b at D
 rw [sa,sb] at D
 exact (not_le_of_gt (sub_lt_sub tb.2 ta.1)) (by linarith)
theorem actual_null_readout{L b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)(q:ℝ):
 tangentNorm L b τ σ q q=0 ∧ tangentNorm L b τ σ q (-q)=0:=by
 constructor <;>rw [actual_tangent_norm hb hτ hσ] <;>ring
#print axioms actual_causal_slopes
#print axioms no_causal_left_to_right
#print axioms no_causal_right_to_left
end AdS5CFT4.Moduli.AcceleratedPair
