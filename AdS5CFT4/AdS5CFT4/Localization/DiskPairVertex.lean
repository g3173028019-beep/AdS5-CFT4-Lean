import AdS5CFT4.Localization.DiskPairAngular
import AdS5CFT4.Localization.WilsonChiralDisk
/-! # Selected J=2 scalar channel in the disconnected F1 two-disk exchange
External physical inputs: the J=2 KK metric fluctuation is
δg=−(4/3)s g+(4/3)∇∇s, the chosen KK harmonic is normalized exactly
as in WilsonChiralDisk, and on a minimal worldsheet the projected
ambient Hessian trace is its intrinsic Laplacian. After vanishing
boundary flux, its integrated half metric trace is −(4/3)∫s dA.
We state the selected area-source coefficient independently with
the canonical Green's normalization, where the boundary leg has
separated-point two-point coefficient 1/(2π²). The exact two-surface
integral and the independent one-circle chiral primary coefficients
are computed in imported modules. No sum over fields is asserted.
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DiskPairVertex
open DiskPairFarLimit
def fluxZ(R z:ℝ):ℝ:=(R^2-z^2)/R
def fluxφ(R z:ℝ):ℝ:=R/(R^2-z^2)
-- Intrinsic area times inverse metric, in the true disk chart.
theorem flux_coefficients {R z:ℝ}(R0:0 < R)(Z:z∈Ioo (0:ℝ) R)(φ:ℝ):
    let X:=AnnulusGeometry.induced (log R) (DiskPairKernel.polar R z) φ 0 (DiskPairKernel.polarVel R z)
    sqrt X.det/(X 0 0)=fluxZ R z ∧ sqrt X.det/(X 1 1)=fluxφ R z:=by
  dsimp only
  have T:=DiskPairKernel.polar_angles R0 Z
  have Q:z/R < 1:=(div_lt_one R0).2 Z.2
  have V:0<z/R:=div_pos Z.1 R0
  have P:0 < 1-(z/R)^2:=by
    nlinarith [mul_pos (sub_pos.mpr Q) (show 0 < 1+z/R by linarith)]
  have D:0 < R^2-z^2:=by nlinarith [mul_pos (sub_pos.mpr Z.2) (add_pos R0 Z.1)]
  rw [DiskPairKernel.disk_area R0 Z φ,AnnulusGeometry.metric T.1 T.2]
  change R/z^2/((0^2+(DiskPairKernel.polarVel R z)^2)/(sin (DiskPairKernel.polar R z))^2)=_ ∧ R/z^2/((cos (DiskPairKernel.polar R z))^2/(sin (DiskPairKernel.polar R z))^2)=_
  unfold fluxZ fluxφ DiskPairKernel.polar DiskPairKernel.polarVel
  rw [sin_arcsin (by have :=div_pos Z.1 R0;linarith) Q.le,cos_arcsin]
  simp only [div_pow,mul_pow,one_pow,sq_sqrt P.le]
  have H:R^2*(R^2)⁻¹-z^2*(R^2)⁻¹=1-(z/R)^2:=by field_simp [R0.ne'] <;>ring
  have H':R^2*R⁻¹^2-z^2*R⁻¹^2=1-(z/R)^2:=by field_simp [R0.ne'] <;>ring
  constructor <;> field_simp [R0.ne',Z.1.ne',P.ne',D.ne',(sqrt_pos.2 P).ne'] <;> ring_nf <;>
    first | (rw [H,sq_sqrt P.le];field_simp [R0.ne'] <;>ring) | (rw [H',sq_sqrt P.le];field_simp [R0.ne'] <;>ring)
-- At J=2 the normalized area coupling is 4/3 of the independent
-- linear KK metric coupling. sqrt(2π²) converts the canonical unit
-- Green field to the unit two-point normalization.
def metricCoefficient(N:ℕ)(lam:ℝ):ℝ:=3*sqrt (2*lam)/(16*π*N)
def canonicalSource(N:ℕ)(lam:ℝ):ℝ:=(4/3:ℝ)*metricCoefficient N lam*sqrt (2*π^2)
theorem canonical_sq {N:ℕ}(N0:0<N){lam:ℝ}(L:0≤lam):
    (canonicalSource N lam)^2=lam/(4*(N:ℝ)^2):=by
  unfold canonicalSource metricCoefficient
  simp only [mul_pow,div_pow,sq_sqrt (by positivity : 0≤2*π^2),sq_sqrt (by positivity : 0≤2*lam)]
  field_simp [pi_ne_zero,show (N:ℝ)≠0 by positivity] <;>ring
def selectedExchange(N:ℕ)(lam R T d:ℝ):ℝ:=(canonicalSource N lam)^2*exchange R T d
def primary(N:ℕ)(lam R:ℝ):ℝ:=R^2*sqrt (2*lam)/(2*N)
theorem primary_product {N:ℕ}(N0:0<N){lam:ℝ}(L:0≤lam)(R T:ℝ):
    primary N lam R*primary N lam T=lam*R^2*T^2/(2*(N:ℝ)^2):=by
  unfold primary
  have H:=sq_sqrt (by positivity : 0≤2*lam)
  field_simp [show (N:ℝ)≠0 by positivity]
  linear_combination H*R^2*T^2
theorem far_selected {N:ℕ}(N0:0<N){lam R T:ℝ}(L:0≤lam)(R0:0<R)(T0:0<T):
    Tendsto (fun e ↦selectedExchange N lam R T (1/e)/e^4) (𝓝[>] (0:ℝ))
      (𝓝 (primary N lam R*primary N lam T)):=by
  have V:(canonicalSource N lam)^2*(2*R^2*T^2)=primary N lam R*primary N lam T:=by
    rw [canonical_sq N0 L,primary_product N0 L]
    field_simp [show (N:ℝ)≠0 by positivity] <;>ring
  have H:=(far_exchange R0 T0).const_mul ((canonicalSource N lam)^2)
  rw [V] at H
  apply H.congr'
  filter_upwards with e
  unfold selectedExchange
  ring
theorem independent_chiral {N:ℕ}(N0:0<N)(lam:ℝ){R:ℝ}(R0:0<R):
    Tendsto (WilsonChiralDisk.coefficient 2 N lam R) (𝓝[>] (0:ℝ)) (𝓝 (primary N lam R)):=by
  simpa [primary] using WilsonChiralDisk.primary_disk (J:=2) (by decide) N0 R0 lam
#print axioms flux_coefficients
#print axioms canonical_sq
#print axioms far_selected
#print axioms independent_chiral
end AdS5CFT4.Localization.DiskPairVertex
