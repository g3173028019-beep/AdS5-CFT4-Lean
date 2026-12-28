import AdS5CFT4.Localization.CanonicalD5Response
import AdS5CFT4.Localization.CanonicalTracefree
import AdS5CFT4.Localization.DefectResponse
/-! # Actual extensive-rank antisymmetric Wilson response, ordered strong limit
For fixed b=√λ, take N→∞ in the true measured exterior log-character.
Divide by b and use its already established strong-source limit.
Convexity of the actual finite-N log-MGF brackets its derivative by
two secants at b/2,b,2b; both secants have the same ordered limit.
This is a derivative statement about the actual finite-rank source,
not formal differentiation of its asymptotic exponent. Exact U(1)
center subtraction and dimension normalization are treated separately.
-/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CanonicalD5SlopeLimit
open CanonicalD5Response CanonicalObservable D5Flux D5Occupation D5Dictionary ExteriorWilson
theorem measured_planar {θ b:ℝ}(B:0<b)(hθ:θ∈Icc 0 π)(lo:0<fraction θ)(hi:fraction θ<1)
    (k:ℕ→ℕ)(K:∀N,k N≤N)(frac:Tendsto (fun N ↦filling N (k N)) atTop (𝓝 (fraction θ))):
    Tendsto (fun N ↦sourceRate N (k N) b/b) atTop (𝓝 (free b (fraction θ))) :=by
  have H:=matrix_model_planar B hθ lo hi k K frac
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
  rw [sourceRate_actual N0 (K N) B]
  rfl
theorem derivative_ordered {θ:ℝ}(hθ:θ∈Icc 0 π)(lo:0<fraction θ)(hi:fraction θ<1)
    (k:ℕ→ℕ)(K:∀N,k N≤N)(frac:Tendsto (fun N ↦filling N (k N)) atTop (𝓝 (fraction θ)))
    {ε:ℝ}(E:0<ε):
    ∀ᶠb:ℝ in atTop,∀ᶠN:ℕ in atTop,|deriv (sourceRate N (k N)) b-moment θ|<ε:=by
  have H:=canonical_strong hθ
  rw [←moment_value] at H
  obtain ⟨R,HR⟩:=Metric.tendsto_atTop.1 H (ε/8) (by positivity)
  filter_upwards [eventually_gt_atTop (max 0 (2*R))] with b B
  have B0:0<b:=(le_max_left _ _).trans_lt B
  have BR:2*R<b:=(le_max_right _ _).trans_lt B
  have L1:|free (b/2) (fraction θ)-moment θ|<ε/8:=by
    simpa [Real.dist_eq] using HR (b/2) (by linarith)
  have L2:|free b (fraction θ)-moment θ|<ε/8:=by
    simpa [Real.dist_eq] using HR b (by linarith)
  have L3:|free (2*b) (fraction θ)-moment θ|<ε/8:=by
    simpa [Real.dist_eq] using HR (2*b) (by linarith)
  have J1:∀ᶠN:ℕ in atTop,|sourceRate N (k N) (b/2)/(b/2)-free (b/2) (fraction θ)|<ε/8:=by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.1 (measured_planar (show 0<b/2 by positivity) hθ lo hi k K frac) (ε/8) (by positivity)
  have J2:∀ᶠN:ℕ in atTop,|sourceRate N (k N) b/b-free b (fraction θ)|<ε/8:=by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.1 (measured_planar B0 hθ lo hi k K frac) (ε/8) (by positivity)
  have J3:∀ᶠN:ℕ in atTop,|sourceRate N (k N) (2*b)/(2*b)-free (2*b) (fraction θ)|<ε/8:=by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.1 (measured_planar (show 0<2*b by positivity) hθ lo hi k K frac) (ε/8) (by positivity)
  filter_upwards [J1,J2,J3] with N P1 P2 P3
  let f:=sourceRate N (k N)
  have C:ConvexOn ℝ univ f:=sourceRate_convex N (k N)
  have D:DifferentiableAt ℝ f b:=sourceRate_diff N (k N) b
  have SL:=C.slope_le_deriv (mem_univ (b/2)) (mem_univ b) (show b/2<b by linarith) D
  have SR:=C.deriv_le_slope (mem_univ b) (mem_univ (2*b)) (show b<2*b by linarith) D
  rw [slope_def_field,show (f b-f (b/2))/(b-b/2)=2*(f b/b)-f (b/2)/(b/2) by field_simp [B0.ne'] <;>ring] at SL
  rw [slope_def_field,show (f (2*b)-f b)/(2*b-b)=2*(f (2*b)/(2*b))-f b/b by field_simp [B0.ne'] <;>ring] at SR
  change |f (b/2)/(b/2)-free (b/2) (fraction θ)|<ε/8 at P1
  change |f b/b-free b (fraction θ)|<ε/8 at P2
  change |f (2*b)/(2*b)-free (2*b) (fraction θ)|<ε/8 at P3
  change |deriv f b-moment θ|<ε
  rw [abs_lt] at P1 P2 P3 L1 L2 L3 ⊢
  constructor <;>linarith [P1.1,P1.2,P2.1,P2.2,P3.1,P3.2,L1.1,L1.2,L2.1,L2.2,L3.1,L3.2]
-- Exact free-center removal is the known order-one contribution in log W;
-- the representation dimension is independent of coupling.
def suSourceRate(N k:ℕ)(b:ℝ):ℝ:=
  sourceRate N k b-rate N k 0-filling N k^2*b^2/(8*N)
theorem su_source_actual {N k:ℕ}(N0:0<N)(K:k≤N){b:ℝ}(B:0<b):
    suSourceRate N k b=suRate N k (b^2/4):=by
  rw [exact_su_rate N0 K (by positivity),suSourceRate,sourceRate_actual N0 K B]
  unfold rate orbit
  ring
theorem su_source_D(N k:ℕ)(b:ℝ):
    HasDerivAt (suSourceRate N k) (deriv (sourceRate N k) b-filling N k^2*b/(4*N)) b:=by
  have H:=(((sourceRate_diff N k b).hasDerivAt.sub_const (rate N k 0)).sub
    ((((hasDerivAt_pow 2 b).const_mul (filling N k^2))).div_const (8*N)))
  apply H.congr_deriv
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
theorem center_small(k:ℕ→ℕ)(K:∀N,k N≤N)(b:ℝ):
    Tendsto (fun N:ℕ ↦filling N (k N)^2*b/(4*N)) atTop (𝓝 0):=by
  have Nlim:Tendsto (fun N:ℕ ↦(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have I:Tendsto (fun N:ℕ ↦(|b|/4)/(N:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop Nlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ ↦norm_nonneg _)) _ I
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
  have P:0<(N:ℝ):=by positivity
  have K0:(k N:ℝ)≤N:=by exact_mod_cast K N
  have F0:0≤filling N (k N):=by unfold filling;positivity
  have F1:filling N (k N)≤1:=(div_le_one P).2 K0
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity : 0≤4*(N:ℝ))]
  apply (div_le_div_iff₀ (by positivity : 0<4*(N:ℝ)) P).2
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ F0 F1 : filling N (k N)^2≤1) (abs_nonneg b)]
theorem su_derivative_ordered {θ:ℝ}(hθ:θ∈Icc 0 π)(lo:0<fraction θ)(hi:fraction θ<1)
    (k:ℕ→ℕ)(K:∀N,k N≤N)(frac:Tendsto (fun N ↦filling N (k N)) atTop (𝓝 (fraction θ)))
    {ε:ℝ}(E:0<ε):
    ∀ᶠb:ℝ in atTop,∀ᶠN:ℕ in atTop,|deriv (suSourceRate N (k N)) b-moment θ|<ε:=by
  filter_upwards [derivative_ordered hθ lo hi k K frac (ε:=ε/2) (by positivity)] with b H
  have C:∀ᶠN:ℕ in atTop,|filling N (k N)^2*b/(4*N)|<ε/2:=by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.1 (center_small k K b) (ε/2) (by positivity)
  filter_upwards [H,C] with N U V
  rw [(su_source_D N (k N) b).deriv]
  rw [abs_lt] at U V ⊢
  constructor <;>linarith [U.1,U.2,V.1,V.2]
#print axioms derivative_ordered
#print axioms su_source_actual
#print axioms su_derivative_ordered
end AdS5CFT4.Localization.CanonicalD5SlopeLimit
