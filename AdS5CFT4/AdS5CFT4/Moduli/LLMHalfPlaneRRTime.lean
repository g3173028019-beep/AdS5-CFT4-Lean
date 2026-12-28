import AdS5CFT4.Moduli.LLMHalfPlaneRRSpace
/-! The remaining temporal LLM two-form components in the actual
Brinkmann transverse polar chart. Multiplication by the normalized
round three-sphere volume form then gives lightcone five-form
magnitudes 4; the two sphere volume orientations must be related
to the independent D3 Penrose volume convention. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.HalfPlane
open Real Filter Set
open scoped Topology

theorem chart_Bt {r s:ℝ}(rp:0<r)(sp:0<s):
    plusBt (transverseX r s) (height r s) = -r^4/4 ∧
    minusBt (transverseX r s) (height r s) = -s^4/4:=by
  have H:0<height r s:=mul_pos rp sp
  rw [actual_plus_Bt H,actual_minus_Bt H]
  unfold U W
  rw [true_distance]
  unfold warpSum transverseX
  constructor <;>ring

/-- True derivatives along arbitrary differentiable positive-radius
paths. No derivative is taken of a limiting ansatz. -/
theorem temporal_jets {r s:ℝ→ℝ}{t p q:ℝ}(R:HasDerivAt r p t)(S:HasDerivAt s q t)
    (rp:0<r t)(sp:0<s t):
    HasDerivAt (fun a=>plusBt (transverseX (r a) (s a)) (height (r a) (s a))) (-(r t)^3*p) t ∧
    HasDerivAt (fun a=>minusBt (transverseX (r a) (s a)) (height (r a) (s a))) (-(s t)^3*q) t:=by
  have ev:∀ᶠ a in 𝓝 t,0<r a ∧ 0<s a:=
    (continuousAt_const.eventually_lt R.continuousAt rp).and
      (continuousAt_const.eventually_lt S.continuousAt sp)
  constructor
  · have d:HasDerivAt (fun a=> -(r a)^4/4) (-(r t)^3*p) t:=by
      apply (((R.fun_pow 4).neg).div_const 4).congr_deriv
      norm_num <;>ring
    apply d.congr_of_eventuallyEq
    filter_upwards [ev] with a h using (chart_Bt h.1 h.2).1
  · have d:HasDerivAt (fun a=> -(s a)^4/4) (-(s t)^3*q) t:=by
      apply (((S.fun_pow 4).neg).div_const 4).congr_deriv
      norm_num <;>ring
    apply d.congr_of_eventuallyEq
    filter_upwards [ev] with a h using (chart_Bt h.1 h.2).2

/-- d(B_t dt) evaluated on any two tangent vectors using their actual
time and radial jets, after the verified spatial cancellation. The
r³ and s³ factors are precisely the radial Jacobians for the two
oriented Euclidean four-volume forms. -/
theorem temporal_pair {r s:ℝ→ℝ}{t p q P Q:ℝ}
    (R:HasDerivAt r p t)(S:HasDerivAt s q t)
    (r₂ s₂:ℝ→ℝ)(R₂:HasDerivAt r₂ P t)(S₂:HasDerivAt s₂ Q t)
    (er:r₂ t=r t)(es:s₂ t=s t)(rp:0<r t)(sp:0<s t)(T W:ℝ):
    deriv (fun a=>plusBt (transverseX (r a) (s a)) (height (r a) (s a))) t*W-
      deriv (fun a=>plusBt (transverseX (r₂ a) (s₂ a)) (height (r₂ a) (s₂ a))) t*T =
      (r t)^3*(T*P-W*p) ∧
    deriv (fun a=>minusBt (transverseX (r a) (s a)) (height (r a) (s a))) t*W-
      deriv (fun a=>minusBt (transverseX (r₂ a) (s₂ a)) (height (r₂ a) (s₂ a))) t*T =
      (s t)^3*(T*Q-W*q):=by
  obtain ⟨A,B⟩:=temporal_jets R S rp sp
  obtain ⟨C,D⟩:=temporal_jets R₂ S₂ (by rwa [er]) (by rwa [es])
  rw [A.deriv,B.deriv,C.deriv,D.deriv,er,es]
  constructor <;>ring

#print axioms temporal_jets
#print axioms temporal_pair
end AdS5CFT4.Moduli.LLM.HalfPlane
