import AdS5CFT4.Localization.RankJumpD5Integral
import AdS5CFT4.Localization.RankJumpMoment
/-! # Dimension-two rank-jump one-point coefficient
Use the separately specified normalized CPO/linearized D5 coupling
of Nagasaki--Yamaguchi (1205.1674, equations 2.14 and 3.15).
The gauge color trace is the actual finite Cartan moment (three
equal SU(2) residues), and the bulk uses the original radial integral.
Only the leading large-k probe comparison is concluded. -/
open Real Filter MeasureTheory Set Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.RankJumpD5Dictionary
open RankJumpNahm RankJumpMoment RankJumpD5Integral
def gauge (lam ξ C:ℝ)(n:ℕ):ℝ:= C*(24*π^2/(sqrt 2*lam*ξ^2))*(∑i:Fin n,(t n i)^2)
def gravity (lam ξ C:ℝ)(n:ℕ):ℝ:= C*(3*sqrt lam/(2*π*sqrt 2*ξ^2))*
    ∫u in Ioi (0:ℝ),kernel (RankJumpD5Probe.slope lam n) u
theorem gauge_rate(lam ξ C:ℝ):
    Tendsto (fun n:ℕ ↦gauge lam ξ C n/(n:ℝ)^3) atTop
        (𝓝 (C*(2*π^2/(sqrt 2*lam*ξ^2)))):=by
  have D: Tendsto (fun n:ℕ ↦C*(24*π^2/(sqrt 2*lam*ξ^2))*((∑i:Fin n,(t n i)^2)/(n:ℝ)^3)) atTop
    (𝓝 (C*(24*π^2/(sqrt 2*lam*ξ^2))*(1/12))):=planar.const_mul _
  convert D using 1
  · funext n;unfold gauge;ring
  · ring
theorem gravity_rate {lam ξ:ℝ}(L:0<lam)(X:0<ξ)(C:ℝ):
    Tendsto (fun n:ℕ ↦gravity lam ξ C n/(n:ℝ)^3) atTop
        (𝓝 (C*(2*π^2/(sqrt 2*lam*ξ^2)))):=by
  let a:=π/sqrt lam
  have A:0<a:=div_pos pi_pos (sqrt_pos.mpr L)
  have E(n:ℕ):RankJumpD5Probe.slope lam n=a*n:=by unfold RankJumpD5Probe.slope a;ring
  have T:Tendsto (RankJumpD5Probe.slope lam) atTop atTop:=by
    change Tendsto (fun n:ℕ↦RankJumpD5Probe.slope lam n) atTop atTop
    simp_rw [E];exact tendsto_natCast_atTop_atTop.const_mul_atTop A
  have R:=(large.comp T).const_mul (C*(3*sqrt lam/(2*π*sqrt 2*ξ^2))*a^3)
  have S: sqrt lam^2=lam:=sq_sqrt L.le
  convert R using 1
  · funext n;unfold gravity;simp only [Function.comp_apply,E,mul_pow];by_cases N:(n:ℝ)=0
    · simp [N]
    · field_simp [A.ne',N] <;>ring
  · unfold a;field_simp [L.ne',X.ne',pi_ne_zero,(sqrt_pos.mpr L).ne',show sqrt 2≠0 by positivity]
    rw [S];ring
theorem same_leading {lam ξ:ℝ}(L:0<lam)(X:0<ξ)(C:ℝ):
    Tendsto (fun n:ℕ ↦(gravity lam ξ C n-gauge lam ξ C n)/(n:ℝ)^3) atTop (𝓝 0):=by
  convert (gravity_rate L X C).sub (gauge_rate lam ξ C) using 1
  · funext n;rw [sub_div]
  · ring
/-- The true large-rank/double-scaling dimensionless normalization. The
coupling may itself depend on the rank: √λ/k→0 is essential for the D5
integral's large-slope expansion. No all-coupling equality is asserted. -/
def normalizer(lam ξ:ℝ)(n:ℕ):ℝ:=sqrt 2*lam*ξ^2/(2*π^2*(n:ℝ)^3)
theorem normalizedColor {lam ξ:ℝ}{n:ℕ}(L:0<lam)(X:0<ξ)(N:0<n)(C:ℝ):
    normalizer lam ξ n*gauge lam ξ C n=12*C*((∑i:Fin n,(t n i)^2)/(n:ℝ)^3):=by
  unfold normalizer gauge
  have nn:(n:ℝ)≠0:=by exact_mod_cast N.ne'
  field_simp [L.ne',X.ne',nn,pi_ne_zero,show sqrt 2≠0 by positivity]
  ring
theorem normalizedD5 {lam ξ:ℝ}{n:ℕ}(L:0<lam)(X:0<ξ)(N:0<n)(C:ℝ):
    normalizer lam ξ n*gravity lam ξ C n=(3*C/4)*
      ((∫u in Ioi (0:ℝ),kernel (RankJumpD5Probe.slope lam n) u)/(RankJumpD5Probe.slope lam n)^3):=by
  have nn:(n:ℝ)≠0:=by exact_mod_cast N.ne'
  have l:(sqrt lam)≠0:=(sqrt_pos.mpr L).ne'
  let K:=∫u in Ioi (0:ℝ),kernel (RankJumpD5Probe.slope lam n) u
  change sqrt 2*lam*ξ^2/(2*π^2*(n:ℝ)^3)*(C*(3*sqrt lam/(2*π*sqrt 2*ξ^2))*K)=
    3*C/4*(K/(RankJumpD5Probe.slope lam n)^3)
  unfold RankJumpD5Probe.slope
  set s:=sqrt lam
  have S:s^2=lam:=sq_sqrt L.le
  rw [←S]
  field_simp [X.ne',nn,pi_ne_zero,l,show sqrt 2≠0 by positivity] <;>ring
theorem double_scaling (lamSeq:ℕ→ℝ){ξ:ℝ}(X:0<ξ)(C:ℝ)
    (pos:∀ᶠ n in atTop,0<lamSeq n)
    (small:Tendsto (fun n:ℕ↦sqrt (lamSeq n)/(n:ℝ)) atTop (𝓝 0)):
    Tendsto (fun n:ℕ↦normalizer (lamSeq n) ξ n*gauge (lamSeq n) ξ C n) atTop (𝓝 C) ∧
    Tendsto (fun n:ℕ↦normalizer (lamSeq n) ξ n*gravity (lamSeq n) ξ C n) atTop (𝓝 C):=by
  have S:Tendsto (fun n:ℕ↦sqrt (lamSeq n)/(n:ℝ)) atTop (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨small,?_⟩
    filter_upwards [pos,eventually_gt_atTop (0:ℕ)] with n h N
    change 0<sqrt (lamSeq n)/(n:ℝ)
    have nn:0<(n:ℝ):=Nat.cast_pos.mpr N
    exact div_pos (sqrt_pos.mpr h) nn
  have T:Tendsto (fun n:ℕ↦RankJumpD5Probe.slope (lamSeq n) n) atTop atTop:=by
    have H:=(tendsto_inv_nhdsGT_zero.comp S).const_mul_atTop pi_pos
    apply H.congr'
    filter_upwards [pos,eventually_gt_atTop (0:ℕ)] with n h N
    change π*(sqrt (lamSeq n)/(n:ℝ))⁻¹=RankJumpD5Probe.slope (lamSeq n) n
    unfold RankJumpD5Probe.slope;rw [inv_div];ring
  constructor
  · have H:=planar.const_mul (12*C)
    have E:12*C*(1/12)=C:=by ring
    rw [E] at H;apply H.congr'
    filter_upwards [pos,eventually_gt_atTop (0:ℕ)] with n h N
    exact (normalizedColor h X N C).symm
  · have H:=(large.comp T).const_mul (3*C/4)
    have E:3*C/4*(4/3)=C:=by ring
    rw [E] at H;apply H.congr'
    filter_upwards [pos,eventually_gt_atTop (0:ℕ)] with n h N
    exact (normalizedD5 h X N C).symm
#print axioms double_scaling
#print axioms same_leading
end AdS5CFT4.Localization.RankJumpD5Dictionary
