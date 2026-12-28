import AdS5CFT4.Protected.ScalarKLRetardedSubtracted
import Mathlib.Analysis.Calculus.MeanValue

/-! Local Lipschitz control of the actual positive power spectral
weight at a strictly timelike invariant s>0. This is needed to
make the real part a genuine finite principal-value integral;
continuity alone from the Poisson theorem does not suffice. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open Real Set Filter MeasureTheory
open scoped Topology

def weightSlope(n:ℕ)(d M x:ℝ):ℝ:=rhoFactor d*
  ((d-2)*x^(d-3)*(x+M)^n-x^(d-2)*((n:ℝ)*(x+M)^(n-1)))/
  ((x+M)^n)^2
lemma weight_jet(n:ℕ)(d M x:ℝ)(hM:0<M)(hx:0<x):
    HasDerivAt (spectralWeight n d M) (weightSlope n d M x) x:=by
  have A:HasDerivAt (fun x:ℝ=>x^(d-2)) ((d-2)*x^(d-3)) x:=by
    convert Real.hasDerivAt_rpow_const (p:=d-2) (Or.inl hx.ne') using 1
    rw [show d-2-1=d-3 by ring]
  have B:HasDerivAt (fun x:ℝ=>(x+M)^n) ((n:ℝ)*(x+M)^(n-1)) x:=by
    convert ((hasDerivAt_id x).add_const M).pow n using 1 <;> first | rfl | (ext y;rfl) | simp [id_eq,mul_one]
  have H:= (A.const_mul (rhoFactor d)).div B (by positivity)
  convert H using 1
  · rfl
  · unfold weightSlope
    ring
lemma slope_continuous(n:ℕ)(d M x:ℝ)(hM:0<M)(hx:0<x):
    ContinuousAt (weightSlope n d M) x:=by
  unfold weightSlope
  have A:=Real.continuousAt_rpow_const x (d-3) (Or.inl hx.ne')
  have B:=Real.continuousAt_rpow_const x (d-2) (Or.inl hx.ne')
  have C:ContinuousAt (fun x:ℝ=>x+M) x:=by fun_prop
  exact (continuousAt_const.mul (((A.const_mul (d-2)).mul (C.pow n)).sub
    (B.mul ((C.pow (n-1)).const_mul (n:ℝ))))).div ((C.pow n).pow 2) (by positivity)
theorem true_weight_lipschitz(n:ℕ)(d M s:ℝ)(hM:0<M)(hs:0<s):
    ∃C:ℝ,0≤C ∧ ∀μ∈poleWindow s,‖spectralWeight n d M μ-spectralWeight n d M s‖≤C*‖μ-s‖:=by
  have A:ContinuousOn (weightSlope n d M) (Icc (s/2) (s+s/2)):=fun x hx=>
    (slope_continuous n d M x hM (lt_of_lt_of_le (half_pos hs) hx.1)).continuousWithinAt
  obtain ⟨B,HB⟩:=isCompact_Icc.exists_bound_of_continuousOn A
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro μ hμ
  have D(y:ℝ)(hy:y∈Icc (s/2) (s+s/2)):DifferentiableAt ℝ (spectralWeight n d M) y:=
    (weight_jet n d M y hM (lt_of_lt_of_le (half_pos hs) hy.1)).differentiableAt
  have U(y:ℝ)(hy:y∈Icc (s/2) (s+s/2)):‖deriv (spectralWeight n d M) y‖≤max B 0:=by
    rw [(weight_jet n d M y hM (lt_of_lt_of_le (half_pos hs) hy.1)).deriv]
    exact (HB y hy).trans (le_max_left _ _)
  exact Convex.norm_image_sub_le_of_norm_deriv_le D U (convex_Icc _ _)
    (show s∈Icc (s/2) (s+s/2) from ⟨by linarith,by linarith⟩)
    (show μ∈Icc (s/2) (s+s/2) from ⟨hμ.1.le,hμ.2.le⟩)
#print axioms weight_jet
#print axioms true_weight_lipschitz
end AdS5CFT4.Protected.ScalarKL
