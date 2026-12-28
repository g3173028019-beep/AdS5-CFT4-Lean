import AdS5CFT4.Localization.OrdinaryLineLocalChord
/-! Original gauge/scalar propagator on a genuine smooth arc. The
curvature remainder is uniformly bounded at short distance; hence
the scalar-vertex UV divergence is locally the straight-line one. -/
noncomputable section
open Real
open scoped InnerProductSpace
namespace AdS5CFT4.Localization.LineVertex
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
def arcKernel(X T:ℝ→E)(ζ a b:ℝ):ℝ:=
  (ζ^2-⟪T a,T b⟫_ℝ)/‖X b-X a‖^2
theorem local_kernel_bound(X T:ℝ→E)(D:∀t,HasDerivAt X (T t) t)(C:Continuous T)
    (U:∀t,‖T t‖=1){M a b:ℝ}(M0:0≤M)(A:a<b)
    (Lip:∀u v,‖T u-T v‖≤M*|u-v|)(S:M*(b-a)≤1)(ζ:ℝ):
    |arcKernel X T ζ a b-(ζ^2-1)/(b-a)^2|≤(4*|ζ^2-1| +2)*M^2:=by
  let δ:=b-a
  let r:=‖X b-X a‖
  let d:=⟪T a,T b⟫_ℝ
  have δ0:0<δ:=sub_pos.mpr A
  obtain ⟨H1,H2,H3⟩:=chord_bounds X T D C U M0 A Lip S
  change δ/2≤r at H1
  change r≤δ at H2
  change δ^2-r^2≤M^2*δ^4 at H3
  have R0:0<r:=lt_of_lt_of_le (by positivity : 0<δ/2) H1
  have Rlo:δ^2/4≤r^2:=by nlinarith [mul_le_mul H1 H1 (by positivity : 0≤δ/2) R0.le]
  have Rhi:r^2≤δ^2:=by nlinarith [mul_le_mul H2 H2 R0.le δ0.le]
  have B:0≤1/r^2-1/δ^2:=sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) Rhi)
  have J:1/r^2-1/δ^2≤4*M^2:=by
    have Q:(1/r^2-1/δ^2)=(δ^2-r^2)/(r^2*δ^2):=by field_simp [R0.ne',δ0.ne'] <;>ring
    rw [Q,div_le_iff₀ (by positivity)]
    have W:=mul_le_mul_of_nonneg_left Rlo (show 0≤4*M^2*δ^2 by positivity)
    nlinarith
  have H:‖T a-T b‖≤M*δ:=by
    have H:=Lip a b
    rw [abs_of_neg (sub_neg.mpr A),neg_sub] at H
    exact H
  have HD:1-d=‖T a-T b‖^2/2:=by unfold d;rw [unit_dot _ _ (U _) (U _)];ring
  have N:0≤(1-d)/r^2:=by rw [HD];positivity
  have K:(1-d)/r^2≤2*M^2:=by
    rw [div_le_iff₀ (by positivity),HD]
    have W:=mul_le_mul H H (norm_nonneg _) (show 0≤M*δ by positivity)
    have V:=mul_le_mul_of_nonneg_left Rlo (show 0≤2*M^2 by positivity)
    nlinarith
  unfold arcKernel
  change |(ζ^2-d)/r^2-(ζ^2-1)/δ^2|≤_
  rw [show (ζ^2-d)/r^2-(ζ^2-1)/δ^2=(ζ^2-1)*(1/r^2-1/δ^2)+(1-d)/r^2 by ring]
  calc _≤|(ζ^2-1)*(1/r^2-1/δ^2)| +|(1-d)/r^2|:=abs_add_le _ _
       _=|ζ^2-1| *(1/r^2-1/δ^2)+(1-d)/r^2:=by rw [abs_mul,abs_of_nonneg B,abs_of_nonneg N]
       _≤|ζ^2-1| *(4*M^2)+2*M^2:=add_le_add (mul_le_mul_of_nonneg_left J (abs_nonneg _)) K
       _=_:=by ring
#print axioms local_kernel_bound
end AdS5CFT4.Localization.LineVertex
