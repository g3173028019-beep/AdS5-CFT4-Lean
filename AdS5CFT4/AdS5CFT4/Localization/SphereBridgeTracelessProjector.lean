import AdS5CFT4.Localization.SphereBridgeStrongLaplaceLimit
/-! # Exact trace-free colour projector correction
The trace-free matrix pairing changes a unit rank-one projector P
to P−I/N. Its real norm² is 1−1/N and its mutual overlap is the
ordinary projector overlap minus 1/N. This is the actual SU(N)
colour-space correction, including opposite signed sources.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix Matrix.Norms.Operator
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected.WickReal.Herm
def centerCoord(N:ℕ):Edge N→ℝ:=fun e↦if e.1=e.2 then (N:ℝ)⁻¹ else 0
theorem center_material(N:ℕ):material (centerCoord N)=((N:ℂ)⁻¹)•(1:MatN N):=by
  ext i j
  rw [Matrix.smul_apply]
  unfold material centerCoord
  by_cases H:i=j
  · subst j;simp [smul_eq_mul]
  · simp [H,Ne.symm H,Matrix.one_apply,smul_eq_mul]
theorem center_dot_trace{N:ℕ}(u:Edge N→ℝ):
    realDot u (centerCoord N)=((N:ℝ)⁻¹)*(Matrix.trace (material u)).re:=by
  have H:=trace_material_pair u (centerCoord N)
  rw [center_material,Matrix.mul_smul,mul_one,Matrix.trace_smul,smul_eq_mul] at H
  have J:=congrArg Complex.re H
  simp only [←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at J
  exact J.symm
theorem real_dot_comm{N:ℕ}(u v:Edge N→ℝ):realDot u v=realDot v u:=by
  unfold realDot;apply sum_congr rfl;intro e _;ring
theorem center_square{N:ℕ}[NeZero N]:realDot (centerCoord N) (centerCoord N)=(N:ℝ)⁻¹:=by
  rw [center_dot_trace,center_material,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fin]
  have E:(N:ℂ)≠0:=by exact_mod_cast (NeZero.ne N)
  rw [inv_mul_cancel₀ E,Complex.one_re,mul_one]
theorem trace_unit_projector{N:ℕ}(v:EuclideanSpace ℂ (Fin N))(V:‖v‖=1):
    Matrix.trace (projector v)=1:=by
  unfold projector
  rw [trace_vecMulVec,←EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,V]
  norm_num
theorem center_projector_dot{N:ℕ}(v:EuclideanSpace ℂ (Fin N))(V:‖v‖=1):
    realDot (projectorCoord v) (centerCoord N)=(N:ℝ)⁻¹:=by
  rw [center_dot_trace,projector_read,trace_unit_projector v V,Complex.one_re,mul_one]
theorem center_diag_dot{N:ℕ}(i:Fin N):realDot (diagCoord i) (centerCoord N)=(N:ℝ)⁻¹:=by
  unfold realDot diagCoord
  rw [sum_eq_single (i,i)]
  · simp [centerCoord]
  · intro e _ E;simp [E]
  · simp
def shiftCoord{N:ℕ}(u:Edge N→ℝ):Edge N→ℝ:=u-centerCoord N
theorem shifted_dot{N:ℕ}[NeZero N](u v:Edge N→ℝ)
    (U:realDot u (centerCoord N)=(N:ℝ)⁻¹)(V:realDot v (centerCoord N)=(N:ℝ)⁻¹):
    realDot (shiftCoord u) (shiftCoord v)=realDot u v-(N:ℝ)⁻¹:=by
  have H:realDot (centerCoord N) v=(N:ℝ)⁻¹:=(real_dot_comm _ _).trans V
  have E:realDot (shiftCoord u) (shiftCoord v)=
      realDot u v-realDot u (centerCoord N)-realDot (centerCoord N) v+realDot (centerCoord N) (centerCoord N):=by
    unfold realDot shiftCoord
    simp_rw [Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
    ring
  rw [E,U,H,center_square];ring
def optVFree(N:ℕ){m:ℕ}(a b:Fin m→ℝ):ℝ:=
    optV a b-(coefSq a+coefSq b+2*coefCross a b)/(N:ℝ)
theorem free_projector_dual_upper{N m:ℕ}[NeZero N](a b:Fin m→ℝ)(v w:EuclideanSpace ℂ (Fin N))
    (V:‖v‖=1)(W:‖w‖=1):
    colourSq (dualColour a b (shiftCoord (projectorCoord v)) (shiftCoord (projectorCoord w)))≤optVFree N a b:=by
  rw [dual_norm_sq,shifted_dot _ _ (center_projector_dot v V) (center_projector_dot v V),
    shifted_dot _ _ (center_projector_dot w W) (center_projector_dot w W),
    shifted_dot _ _ (center_projector_dot v V) (center_projector_dot w W),
    unit_projector_square v V,unit_projector_square w W]
  have H:=projector_dual_upper a b v w V W
  rw [dual_norm_sq,unit_projector_square v V,unit_projector_square w W,mul_one,mul_one] at H
  unfold optVFree
  rw [show coefSq a*(1-(N:ℝ)⁻¹)+coefSq b*(1-(N:ℝ)⁻¹)+
      2*coefCross a b*(realDot (projectorCoord v) (projectorCoord w)-(N:ℝ)⁻¹)=
      (coefSq a+coefSq b+2*coefCross a b*realDot (projectorCoord v) (projectorCoord w))-
      (coefSq a+coefSq b+2*coefCross a b)/(N:ℝ) by ring]
  exact sub_le_sub_right H _
theorem free_diagonal_dual_opt{N m:ℕ}[NeZero N](a b:Fin m→ℝ)(i k:Fin N)
    (S:if 0≤coefCross a b then i=k else i≠k):
    colourSq (dualColour a b (shiftCoord (diagCoord i)) (shiftCoord (diagCoord k)))=optVFree N a b:=by
  have H:=diagonal_dual_opt a b i k S
  rw [dual_norm_sq] at H
  rw [dual_norm_sq,shifted_dot _ _ (center_diag_dot i) (center_diag_dot i),
    shifted_dot _ _ (center_diag_dot k) (center_diag_dot k),
    shifted_dot _ _ (center_diag_dot i) (center_diag_dot k)]
  unfold optVFree
  rw [←H]
  ring
theorem free_opt_nonneg{N m:ℕ}[NeZero N](N2:2≤N)(a b:Fin m→ℝ):0≤optVFree N a b:=by
  obtain ⟨i,k,S⟩:=choose_diagonal N2 a b
  rw [←free_diagonal_dual_opt a b i k S];exact colour_sq_nonneg _
#print axioms shifted_dot
#print axioms free_projector_dual_upper
#print axioms free_diagonal_dual_opt
end AdS5CFT4.Localization.SphereBridge
