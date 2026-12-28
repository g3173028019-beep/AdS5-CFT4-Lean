import AdS5CFT4.Localization.RankJumpD5Probe
/-! # Dimension-two D3--D5 one-point probe radial integral
Use the actual linearized D5 coupling as input (1205.1674 eq. 3.15).
For ℓ=1 the denominator is [(1−κu)^2+u²]^(5/2) on u>0.
Complete the square and evaluate the whole half-line by a genuine
primitive. No approximation of grazing the pole is used. -/
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.RankJumpD5Integral
def A (k:ℝ):=1+k^2
def v(k u:ℝ):=A k*u-k
def den(k u:ℝ):=(1-k*u)^2+u^2
def r(x:ℝ):=x/sqrt (1+x^2)
def F(k u:ℝ):=A k*sqrt (A k)*(r (v k u)-(r (v k u))^3/3)
def kernel(k u:ℝ):=1/(den k u^2*sqrt (den k u))
theorem Ap(k:ℝ):0<A k:=by unfold A;positivity
theorem square(k u:ℝ):1+(v k u)^2=A k*den k u:=by unfold v A den;ring
theorem denpos(k u:ℝ):0<den k u:=by
  have E:=square k u
  have P:0<(1+(v k u)^2):=by positivity
  apply pos_of_mul_pos_left _ (Ap k).le
  rw [mul_comm,←E];exact P
theorem dr(x:ℝ):HasDerivAt r (1/(sqrt (1+x^2)^3)) x:=by
  have P:0<1+x^2:=by positivity
  have D:=((hasDerivAt_sqrt P.ne').comp x (((hasDerivAt_id x).pow 2).const_add 1))
  unfold r
  convert (hasDerivAt_id x).fun_div D (sqrt_pos.mpr P).ne' using 1
  · ext y;rfl
  · have S:=sq_sqrt P.le
    simp only [Function.comp_apply,id_eq,Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [(sqrt_pos.mpr P).ne']
    rw [S] <;>ring
theorem primitive (k u:ℝ):HasDerivAt (F k) (kernel k u) u:=by
  have P:=Ap k
  have D:=denpos k u
  have J:=square k u
  have S:0<1+(v k u)^2:=by positivity
  have K:HasDerivAt (v k) (A k) u:=by unfold v;simpa using ((hasDerivAt_id u).const_mul (A k)).sub_const k
  have V:HasDerivAt (fun x ↦r (v k x)) (1/sqrt (1+(v k u)^2)^3*A k) u:=(dr (v k u)).comp u K
  unfold F kernel
  convert (V.sub ((V.pow 3).div_const 3)).const_mul (A k*sqrt (A k)) using 1
  unfold r;rw [J,Real.sqrt_mul P.le]
  have P':sqrt (A k)≠0:=(sqrt_pos.mpr P).ne'
  have D':sqrt (den k u)≠0:=(sqrt_pos.mpr D).ne'
  have L:=sq_sqrt P.le
  have M:=sq_sqrt D.le
  field_simp [P.ne',D.ne',P',D']
  norm_num [div_pow,mul_pow]
  rw [L,M]
  rw [show v k u^2=A k*den k u-1 by linarith [J]]
  field_simp [P.ne',D.ne'] <;> ring

theorem rpos_lim:Tendsto r atTop (𝓝 1):=by
  have X:Tendsto (fun x:ℝ ↦x⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have L:Tendsto (fun x:ℝ ↦(sqrt (1+(x⁻¹)^2))⁻¹) atTop (𝓝 1):=by
    have G:=((tendsto_const_nhds (x:=(1:ℝ))).add (X.pow 2)).sqrt.inv₀ (by norm_num)
    simpa using G
  apply L.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x H
  unfold r
  have E:sqrt (1+x^2)=x*sqrt (1+x⁻¹^2):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    field_simp [H.ne'] <;>ring
  rw [E];field_simp [H.ne',ne_of_gt (sqrt_pos.mpr (by positivity :0<1+x⁻¹^2))]
theorem F_lim(k:ℝ):Tendsto (F k) atTop (𝓝 (A k*sqrt (A k)*(2/3))) :=by
  have V:Tendsto (v k) atTop atTop:=by unfold v;exact tendsto_atTop_add_const_right _ (-k) (tendsto_id.const_mul_atTop (Ap k))
  have L:=rpos_lim.comp V
  have T:=((L.sub ((L.pow 3).div_const 3)).const_mul (A k*sqrt (A k)))
  norm_num at T ⊢;exact T
theorem actual (k:ℝ):
    (∫u in Ioi (0:ℝ),kernel k u)=A k*sqrt (A k)*(2/3+r k-(r k)^3/3):=by
  have X:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=(0:ℝ)) (fun u _ ↦primitive k u)
    (fun u _ ↦by unfold kernel;positivity) (F_lim k)
  rw [X];unfold F v r;simp [A];ring
theorem large:Tendsto (fun k:ℝ ↦(∫u in Ioi (0:ℝ),kernel k u)/k^3) atTop (𝓝 (4/3)):=by
  have X:Tendsto (fun k:ℝ ↦k⁻¹^2) atTop (𝓝 0):=by simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2
  have L:Tendsto (fun k:ℝ ↦1+k⁻¹^2) atTop (𝓝 1):=by simpa using tendsto_const_nhds.add X
  have P:Tendsto (fun k:ℝ ↦(1+k⁻¹^2)*sqrt (1+k⁻¹^2)) atTop (𝓝 1):=by simpa using L.mul L.sqrt
  have Q:Tendsto (fun k:ℝ ↦2/3+r k-(r k)^3/3) atTop (𝓝 (4/3)):=by
    convert (tendsto_const_nhds.add rpos_lim).sub ((rpos_lim.pow 3).div_const 3) using 1 <;>norm_num
  apply (show Tendsto (fun k:ℝ ↦(1+k⁻¹^2)*sqrt (1+k⁻¹^2)*(2/3+r k-(r k)^3/3)) atTop (𝓝 (4/3)) by simpa using P.mul Q).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k K
  have E:sqrt (A k)=k*sqrt (1+k⁻¹^2):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (Ap k).le,mul_pow,sq_sqrt (by positivity)]
    unfold A;field_simp [K.ne'];ring
  rw [actual,E];unfold A;field_simp [K.ne'];ring
#print axioms large
#print axioms primitive
#print axioms actual
end AdS5CFT4.Localization.RankJumpD5Integral
