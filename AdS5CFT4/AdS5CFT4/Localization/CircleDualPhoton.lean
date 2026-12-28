import AdS5CFT4.Localization.CircleReduction
/-! # Actual Lorentzian first-order dual photon elimination
b^μ=ε^{μνρ}F_{νρ}/2 in three dimensions; the action from the literal
4d periodic integral already supplies b²/(2e3²), holonomy derivative
w=dϕ and θ coupling. Introduce the first-order Lagrange multiplier
−b·dσ/(2π) imposing Bianchi (unit electric charge and flux 2πn).
Compute the exact first variation in all three b components, prove
its unique stationary solution, then substitute into the original
first-order action. The dual photon is local here; its global period
is established separately from quantized flux phase, not assumed
noncompact. This is not the full quantum non-Abelian dualization.
-/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.CircleDualPhoton
open CircleReduction

def combined(θ:ℝ)(w s:V3):V3:=fun i↦s i-θ/(2*Real.pi)*w i
def master(e3 L θ:ℝ)(b w s:V3)(u:gradients):ℝ:=
  angularLag3 e3 L θ b w u-dot3 b s/(2*Real.pi)
def target(e3 θ:ℝ)(w s:V3):V3:=
  fun i↦e3/(2*Real.pi)*eta3 i*combined θ w s i
def residual(e3 θ:ℝ)(b w s:V3):V3:=
  fun i↦eta3 i*b i/e3-combined θ w s i/(2*Real.pi)
def shiftVector(b h:V3)(t:ℝ):V3:=fun i↦b i+t*h i
theorem actual_variation{e3:ℝ}(E:e3≠0)(L θ t:ℝ)(b w s h:V3)(u:gradients):
    master e3 L θ (shiftVector b h t) w s u-master e3 L θ b w s u=
      t*dot3 h (residual e3 θ b w s)+t^2*norm3 h/(2*e3):=by
  unfold master angularLag3 residual combined shiftVector
  simp [dot3_explicit,norm3_explicit,eta3]
  field_simp [E,Real.pi_ne_zero]
  <;>ring
theorem actual_derivative{e3:ℝ}(E:e3≠0)(L θ:ℝ)(b w s h:V3)(u:gradients):
    HasDerivAt (fun t:ℝ↦master e3 L θ (shiftVector b h t) w s u)
      (dot3 h (residual e3 θ b w s)) 0:=by
  have F(t:ℝ):master e3 L θ (shiftVector b h t) w s u=
      master e3 L θ b w s u+t*dot3 h (residual e3 θ b w s)+t^2*norm3 h/(2*e3):=by
    have H:=actual_variation E L θ t b w s h u
    linarith only [H]
  simp_rw [F]
  have U:=((hasDerivAt_id' (0:ℝ)).mul_const (dot3 h (residual e3 θ b w s))).const_add (master e3 L θ b w s u)
  have V:=(((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (norm3 h)).div_const (2*e3)
  have D:=U.add V
  convert D using 1 <;> simp
theorem dot_nondegenerate(v:V3)(H:∀h:V3,dot3 h v=0):v=0:=by
  funext i
  have G:=H (Pi.single i (1:ℝ))
  unfold dot3 at G
  simpa [Pi.single_apply] using G
theorem residual_factor{e3:ℝ}(E:e3≠0)(θ:ℝ)(b w s:V3)(i:Fin 3):
    residual e3 θ b w s i=eta3 i/e3*(b i-target e3 θ w s i):=by
  fin_cases i <;>
    simp [residual,target,eta3] <;>
    field_simp [E,Real.pi_ne_zero] <;> ring
theorem stationary_iff{e3:ℝ}(E:e3≠0)(θ:ℝ)(b w s:V3):
    (∀h:V3,dot3 h (residual e3 θ b w s)=0)↔b=target e3 θ w s:=by
  constructor
  · intro H;have R:=dot_nondegenerate _ H
    funext i
    have Q:=congrFun R i
    rw [residual_factor E] at Q
    have eta0:eta3 i≠0:=by fin_cases i <;>simp [eta3]
    exact sub_eq_zero.mp ((mul_eq_zero.mp Q).resolve_left (div_ne_zero eta0 E))
  · rintro rfl h
    have H:residual e3 θ (target e3 θ w s) w s=0:=by
      funext i;rw [residual_factor E,sub_self,mul_zero];rfl
    rw [H]
    simp [dot3]
def dualLag(e3 L θ:ℝ)(w s:V3)(u:gradients):ℝ:=
  -scalar3 u/(2*e3)-norm3 w/(2*e3*L^2)-e3*norm3 (combined θ w s)/(8*Real.pi^2)
theorem actual_dual{e3:ℝ}(E:e3≠0)(L θ:ℝ)(w s:V3)(u:gradients):
    master e3 L θ (target e3 θ w s) w s u=dualLag e3 L θ w s u:=by
  unfold master angularLag3 target dualLag combined
  simp [dot3_explicit,norm3_explicit,eta3]
  field_simp [E,Real.pi_ne_zero]
  <;>ring

/-- At θ=0 put the eighth scalar in the same mass-dimension-one
normalization as the other seven: Y=e3 σ/(2π). -/
theorem actual_eighth_scalar{e3:ℝ}(E:e3≠0)(L:ℝ)(w s:V3)(u:gradients):
    dualLag e3 L 0 w s u=
    -scalar3 u/(2*e3)-norm3 w/(2*e3*L^2)-norm3 (fun i↦e3/(2*Real.pi)*s i)/(2*e3):=by
  unfold dualLag combined
  simp [scaled_norm]
  field_simp [E,Real.pi_ne_zero]
  <;>ring
#print axioms actual_derivative
#print axioms stationary_iff
#print axioms actual_dual
#print axioms actual_eighth_scalar
end AdS5CFT4.Localization.CircleDualPhoton
