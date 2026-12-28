import Mathlib
/-! Local contour UV universality for actual C¹ unit-speed curves with
a Lipschitz tangent. The chord length bounds come from the genuine
vector FTC and tangent projections, not a formal Taylor truncation. -/
noncomputable section
open Real MeasureTheory Set intervalIntegral
open scoped InnerProductSpace
namespace AdS5CFT4.Localization.LineVertex
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
theorem unit_dot (u v:E)(U:‖u‖=1)(V:‖v‖=1):
    ⟪u,v⟫_ℝ=1-‖u-v‖^2/2:=by
  rw [norm_sub_sq_real,U,V];ring
theorem chord_bounds (X T:ℝ→E)(D:∀t,HasDerivAt X (T t) t)(C:Continuous T)
    (U:∀t,‖T t‖=1){M a b:ℝ}(M0:0≤M)(A:a<b)
    (Lip:∀u v,‖T u-T v‖≤M*|u-v|)(S:M*(b-a)≤1):
    (b-a)/2≤‖X b-X a‖ ∧ ‖X b-X a‖≤b-a ∧
    (b-a)^2-‖X b-X a‖^2≤M^2*(b-a)^4:=by
  let δ:=b-a
  have δ0:0<δ:=sub_pos.mpr A
  have FI:(∫t in a..b,T t)=X b-X a:=integral_eq_sub_of_hasDerivAt (fun t _↦D t) (C.intervalIntegrable _ _)
  have HI:‖X b-X a‖≤δ:=by
    rw [←FI]
    calc _≤∫t in a..b,‖T t‖:=norm_integral_le_integral_norm A.le
         _=δ:=by simp_rw [U];simp [δ,smul_eq_mul]
  have F:∀t∈Icc a b,1-(M*δ)^2/2≤⟪T a,T t⟫_ℝ:=by
    intro t V
    have H:‖T a-T t‖≤M*δ:=by
      calc _≤M*|a-t|:=Lip a t
           _=M*(t-a):=by rw [abs_of_nonpos (sub_nonpos.mpr V.1)];ring
           _≤M*δ:=mul_le_mul_of_nonneg_left (by unfold δ;linarith [V.2]) M0
    rw [unit_dot _ _ (U _) (U _)]
    have J:=mul_le_mul H H (norm_nonneg _) (by positivity : 0≤M*δ)
    nlinarith
  have Hproj:(∫t in a..b,⟪T a,T t⟫_ℝ)=⟪T a,X b-X a⟫_ℝ:=by
    rw [←FI]
    exact (innerSL ℝ (T a)).intervalIntegral_comp_comm (C.intervalIntegrable _ _)
  have P:Continuous (fun t↦⟪T a,T t⟫_ℝ):=(innerSL ℝ (T a)).continuous.comp C
  have B:=integral_mono_on (μ:=volume) A.le (continuous_const.intervalIntegrable a b) (P.intervalIntegrable a b) F
  rw [Hproj,intervalIntegral.integral_const] at B
  have BB:δ*(1-(M*δ)^2/2)≤‖X b-X a‖:=by
    have J:=real_inner_le_norm (T a) (X b-X a)
    rw [U,one_mul] at J
    simpa [δ,smul_eq_mul] using B.trans J
  have P0:0≤M*δ:=by positivity
  have P1:(M*δ)^2≤1:=by
    nlinarith [mul_le_mul S S P0 (by norm_num : (0:ℝ)≤1)]
  have Hhalf:δ/2≤‖X b-X a‖:=by
    linarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤1-(M*δ)^2/2 by linarith) δ0.le]
  have R:δ-‖X b-X a‖≤δ*(M*δ)^2/2:=by linarith
  have Y:(δ-‖X b-X a‖)*(δ+‖X b-X a‖)≤(δ*(M*δ)^2/2)*(2*δ):=by
    apply mul_le_mul R
    · linarith
    · positivity
    · positivity
  exact ⟨Hhalf,HI,by
    change δ^2-‖X b-X a‖^2≤M^2*δ^4
    calc _=(δ-‖X b-X a‖)*(δ+‖X b-X a‖):=by ring
         _≤(δ*(M*δ)^2/2)*(2*δ):=Y
         _=_:=by ring⟩
#print axioms chord_bounds
end AdS5CFT4.Localization.LineVertex
