import AdS5CFT4.Localization.CanonicalSlopeSqueeze
import AdS5CFT4.Localization.ExteriorCenter
/-! # Physical coupling derivative of actual measured U(N) and SU(N) exterior loops
The derivative λ∂λ log W/(2π²) is the standard independent half-BPS
Wilson response (interpretation as Bremsstrahlung via Ward is a
physical input). The generic ordered slope theorem is now connected
by actual chain differentiation λ=b². The exact centre subtraction
and representation-dimension normalization of SU(N) are handled
before taking limits. No derivative is interchanged with the rank
limit; the ordered value limits are the previously established
independent mathematical inputs.
-/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CanonicalD5MeasuredResponse
open ExteriorWilson CanonicalD5Response CanonicalSlopeSqueeze
def loopU(N k:ℕ)(lam:ℝ):ℝ:=extU N k (sqrt ((lam/4)/N))
def loopSU(N k:ℕ)(lam:ℝ):ℝ:=extSU N k (sqrt ((lam/4)/N))/(N.choose k:ℝ)
def response(w:ℝ→ℝ)(lam:ℝ):ℝ:=lam/(2*π^2)*deriv (fun l ↦log (w l)) lam
theorem log_D {N k:ℕ}(N0:0<N)(K:k≤N){b:ℝ}(B:0<b):
    HasDerivAt (fun lam ↦log (loopU N k lam)) ((N:ℝ)*deriv (sourceRate N k) b/(2*b)) (b^2):=by
  have P:0<(N:ℝ):=by positivity
  have S:HasDerivAt sqrt (1/(2*b)) (b^2):=by
    apply (((hasDerivAt_id' (b^2)).sqrt (sq_pos_of_pos B).ne')).congr_deriv
    rw [sqrt_sq B.le]
  have D:=(((sourceRate_diff N k (sqrt (b^2))).hasDerivAt.const_mul (N:ℝ)).comp (b^2) S)
  rw [sqrt_sq B.le] at D
  have E:HasDerivAt (fun lam ↦(N:ℝ)*sourceRate N k (sqrt lam))
      ((N:ℝ)*deriv (sourceRate N k) b/(2*b)) (b^2):=by
    apply D.congr_deriv
    ring
  apply E.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (sq_pos_of_pos B)] with lam L
  rw [sourceRate_actual N0 K (sqrt_pos.2 L),sq_sqrt L.le]
  unfold loopU
  field_simp [P.ne']
theorem response_actual {N k:ℕ}(N0:0<N)(K:k≤N){b:ℝ}(B:0<b):
    response (loopU N k) (b^2)/((N:ℝ)*b)=responseScale N k b:=by
  unfold response responseScale
  rw [(log_D N0 K B).deriv]
  field_simp [pi_ne_zero,B.ne',show (N:ℝ)≠0 by positivity] <;>ring
theorem su_log_exact {N k:ℕ}(N0:0<N)(K:k≤N){lam:ℝ}(L:0≤lam):
    log (loopSU N k lam)=log (loopU N k lam)-((k:ℝ)/N)^2*lam/8-log (N.choose k:ℝ):=by
  have P:0<(N:ℝ):=by positivity
  have Z:0<(N.choose k:ℝ):=by exact_mod_cast Nat.choose_pos K
  unfold loopSU loopU
  rw [exterior_SU_factor N0,log_div (mul_pos (exp_pos _) (exterior_pos K _)).ne' Z.ne',
    log_mul (exp_pos _).ne' (exterior_pos K _).ne',log_exp,mul_pow,sq_sqrt (by positivity : 0≤(lam/4)/N)]
  field_simp [P.ne'] <;>ring
theorem su_log_D {N k:ℕ}(N0:0<N)(K:k≤N){b:ℝ}(B:0<b):
    HasDerivAt (fun lam ↦log (loopSU N k lam))
      ((N:ℝ)*deriv (sourceRate N k) b/(2*b)-((k:ℝ)/N)^2/8) (b^2):=by
  have Q:=(((hasDerivAt_id' (b^2)).const_mul (((k:ℝ)/N)^2/8)))
  have H:=(((log_D N0 K B).sub Q).sub_const (log (N.choose k:ℝ)))
  have R:HasDerivAt (fun lam ↦log (loopU N k lam)-((k:ℝ)/N)^2/8*lam-log (N.choose k:ℝ))
      ((N:ℝ)*deriv (sourceRate N k) b/(2*b)-((k:ℝ)/N)^2/8) (b^2):=by
    apply H.congr_deriv
    ring
  apply R.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (sq_pos_of_pos B)] with lam L
  rw [su_log_exact N0 K L.le]
  ring
theorem su_response_actual {N k:ℕ}(N0:0<N)(K:k≤N){b:ℝ}(B:0<b):
    response (loopSU N k) (b^2)/((N:ℝ)*b)=
      responseScale N k b-((k:ℝ)/N)^2*b/(16*π^2*N):=by
  unfold response responseScale
  rw [(su_log_D N0 K B).deriv]
  field_simp [pi_ne_zero,B.ne',show (N:ℝ)≠0 by positivity] <;>ring
theorem center_zero(k:ℕ→ℕ)(K:∀N,k N≤N)(b:ℝ):
    Tendsto (fun N:ℕ ↦((k N:ℝ)/N)^2*b/(16*π^2*N)) atTop (𝓝 0):=by
  have Nlim:Tendsto (fun N:ℕ ↦(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have I:Tendsto (fun N:ℕ ↦(|b|/(16*π^2))/(N:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop Nlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ ↦norm_nonneg _)) _ I
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
  have P:0<(N:ℝ):=by positivity
  have K0:(k N:ℝ)≤N:=by exact_mod_cast K N
  have F0:0≤(k N:ℝ)/N:=by positivity
  have F1:(k N:ℝ)/N≤1:=(div_le_one P).2 K0
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity : 0≤16*π^2*(N:ℝ))]
  rw [div_div]
  exact div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ F0 F1 : ((k N:ℝ)/N)^2≤1) (abs_nonneg b)) (by positivity)
theorem physical_ordered(k:ℕ→ℕ)(K:∀N,k N≤N)(F:ℝ→ℝ)(c:ℝ)
    (fixed:∀ b:ℝ,0<b→Tendsto (fun N ↦sourceRate N (k N) b/b) atTop (𝓝 (F b)))
    (strong:Tendsto F atTop (𝓝 c)){ε:ℝ}(E:0<ε):
    ∀ᶠb:ℝ in atTop,∀ᶠN:ℕ in atTop,|response (loopSU N (k N)) (b^2)/((N:ℝ)*b)-c/(4*π^2)|<ε:=by
  filter_upwards [eventually_gt_atTop (0:ℝ),normalized_ordered k F c fixed strong (ε:=ε/2) (by positivity)] with b B H
  have J:∀ᶠN:ℕ in atTop,|((k N:ℝ)/N)^2*b/(16*π^2*N)|<ε/2:=by
    simpa only [Real.dist_eq,sub_zero] using Metric.tendsto_nhds.1 (center_zero k K b) (ε/2) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ),H,J] with N N0 U V
  rw [su_response_actual N0 (K N) B]
  rw [abs_lt] at U V ⊢
  constructor <;>linarith [U.1,U.2,V.1,V.2]
#print axioms response_actual
#print axioms su_response_actual
#print axioms physical_ordered
end AdS5CFT4.Localization.CanonicalD5MeasuredResponse
