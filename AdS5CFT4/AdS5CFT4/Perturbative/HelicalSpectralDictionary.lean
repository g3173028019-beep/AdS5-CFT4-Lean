import AdS5CFT4.Perturbative.CoherentHelixLimit
/-! # Independent weak/strong circular spectral symbol

The physical spin/tension is ω=J/√λ and the string spectral coordinate scales
as z=2πω/β. On the weak side the (normalization removed) actual rational
rapidity is −1/2−i cot(β/L)/2. This compares a sequence of coherent matrix
elements versus a sequence of classical string Floquet traces; it is not a
claim about exact Bethe eigenstates or an all-coupling transfer matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HelicalTransfer
open Filter Set Real Complex CircularCurve MagnonRep
open scoped Topology
set_option backward.isDefEq.respectTransparency false
theorem string_ratio {w:ℝ} (W:0<w) (m r:ℝ):
    quasi w m (r*w)=2*π*r*Real.sqrt (1+(m*r)^2)/(w⁻¹^2-r^2):=by
  have M:mag w m (r*w)=w*Real.sqrt (1+(m*r)^2):=by
    unfold mag;rw [show w^2+(m*(r*w))^2=w^2*(1+(m*r)^2) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq W.le]
  have T:w⁻¹^2-r^2=(1-(r*w)^2)/w^2:=by field_simp [W.ne'] <;>ring
  unfold quasi step;rw [M,T];by_cases E:1-(r*w)^2=0
  · simp [E]
  · field_simp [W.ne',E] <;>ring
theorem fast {a:ℝ} (A:0<a) (m:ℤ):
    Tendsto (fun w:ℝ=>quasi w (m:ℝ) ((2*π/a)*w)) atTop (𝓝 (-energy a (2*π*m))):=by
  let r:=2*π/a;have R:0<r:=by dsimp [r];positivity
  have D:a*r=2*π:=by dsimp [r];field_simp
  have S:a*Real.sqrt (1+((m:ℝ)*r)^2)=energy a (2*π*m):=by
    calc _=Real.sqrt (a^2)*Real.sqrt (1+((m:ℝ)*r)^2):=by rw [Real.sqrt_sq A.le]
         _=_:=by rw [←Real.sqrt_mul (sq_nonneg _)];unfold energy;congr 1;linear_combination ((a*r+2*π)*(m:ℝ)^2)*D
  have J:2*π*r*Real.sqrt (1+((m:ℝ)*r)^2)/(0^2-r^2)= -energy a (2*π*m):=by
    rw [←S,←D];field_simp [R.ne'] <;>ring
  have U:Tendsto (fun w:ℝ=>2*π*r*Real.sqrt (1+((m:ℝ)*r)^2)/(w⁻¹^2-r^2)) atTop
       (𝓝 (2*π*r*Real.sqrt (1+((m:ℝ)*r)^2)/(0^2-r^2))) :=
    tendsto_const_nhds.div ((tendsto_inv_atTop_zero.pow 2).sub_const _) (by simp [R.ne'])
  rw [J] at U;apply U.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with w W;exact (string_ratio W m r).symm
theorem same_class_function {a:ℝ} (A:0<a) (m:ℤ):
    let c:ℂ:=2*Real.cos (energy a (2*π*m))
    Tendsto (fun n:ℕ=>expectation (a/n) (2*π*m/n) n) atTop (𝓝 c) ∧
    Tendsto (fun w:ℝ=>phase (quasi w (m:ℝ) ((2*π/a)*w))+phase (-quasi w (m:ℝ) ((2*π/a)*w))) atTop (𝓝 c):=by
  refine ⟨continuum A m,?_⟩
  have E (t:ℝ):phase t+phase (-t)=(2:ℂ)*(Real.cos t:ℂ):=by
    simp only [phase,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg];ring
  have L:Tendsto (fun w:ℝ=>Real.cos (quasi w m ((2*π/a)*w))) atTop (𝓝 (Real.cos (-energy a (2*π*m)) )):=
    Real.continuous_cos.continuousAt.tendsto.comp (fast A m)
  simp_rw [E];simpa only [Real.cos_neg] using L.ofReal.const_mul (2:ℂ)
end AdS5CFT4.Perturbative.HelicalTransfer
#print axioms AdS5CFT4.Perturbative.HelicalTransfer.same_class_function
