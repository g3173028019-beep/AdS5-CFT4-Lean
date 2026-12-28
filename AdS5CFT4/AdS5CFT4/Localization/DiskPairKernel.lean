import AdS5CFT4.Localization.AnnulusGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
/-! # Actual disconnected circular F1 disk elements and scaled BF exchange
The two circles lie in parallel (x₁,x₂) boundary planes separated
by d in x₃. Each worldsheet is a genuine hemispherical disk, whose
induced area is independently recovered from AnnulusGeometry.
The scalar exchange kernel is the literal canonical BF Δ=2
closed form, previously derived in Protected.BFGreenChordal.
For ε=1/d the two disk-area factors cancel z²r² in the propagator;
the exact remaining scaled rational square-root kernel is regular
at ε=0. Its independent double integral limit is in DiskPairFarLimit.
No metric KK worldsheet coupling is identified by fiat.
-/
open Real Set Matrix
noncomputable section
namespace AdS5CFT4.Localization.DiskPairKernel
open AnnulusGeometry
def polar(R z:ℝ):ℝ:=arcsin (z/R)
def polarVel(R z:ℝ):ℝ:=1/(R*sqrt (1-(z/R)^2))
def radius(R z:ℝ):ℝ:=sqrt (R^2-z^2)
theorem polar_D {R z:ℝ}(R0:0 < R)(Z:z∈Ioo (0:ℝ) R):HasDerivAt (polar R) (polarVel R z) z:=by
  have P:0 < z/R:=div_pos Z.1 R0
  have Q:z/R<1:=(div_lt_one R0).2 Z.2
  have D:=((hasDerivAt_id' z).div_const R)
  apply ((hasDerivAt_arcsin (by linarith : z/R≠ -1) Q.ne).comp z D).congr_deriv
  unfold polarVel
  ring
theorem polar_angles {R z:ℝ}(R0:0 < R)(Z:z∈Ioo (0:ℝ) R):
    0 < polar R z ∧ polar R z<π/2:=by
  unfold polar;rw [arcsin_pos,arcsin_lt_pi_div_two]
  exact ⟨div_pos Z.1 R0,(div_lt_one R0).2 Z.2⟩
theorem actual_radius {R z:ℝ}(R0:0 < R)(Z:z∈Ioo (0:ℝ) R):
    r (log R) (polar R z)=radius R z:=by
  unfold r polar radius;rw [exp_log R0,cos_arcsin]
  apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).1
  have P:0 < z/R:=div_pos Z.1 R0
  have D:0 < 1-(z/R)^2:=by nlinarith [mul_pos (sub_pos.mpr ((div_lt_one R0).2 Z.2)) (show 0<1+z/R by linarith)]
  rw [mul_pow,sq_sqrt D.le,sq_sqrt (by nlinarith [mul_pos (sub_pos.mpr Z.2) (add_pos R0 Z.1)] : 0≤ R^2-z^2)]
  field_simp [R0.ne'] <;>ring
theorem actual_height {R z:ℝ}(R0:0 < R)(Z:z∈Ioo (0:ℝ) R):
    AnnulusGeometry.z (log R) (polar R z)=z:=by
  unfold AnnulusGeometry.z polar
  rw [exp_log R0,sin_arcsin (by have :=div_pos Z.1 R0;linarith) ((div_le_one R0).2 Z.2.le)]
  field_simp [R0.ne']
theorem actual_disk_tangent {R z:ℝ}(R0:0 < R)(Z:z∈Ioo (0:ℝ) R)(φ:ℝ):
    HasDerivAt (fun z ↦cartesian (log R) (polar R z) φ)
      (tangent (log R) (polar R z) φ 0 (polarVel R z)) z:=
  actual_tangent (hasDerivAt_const z (log R)) (polar_D R0 Z) φ
theorem disk_area {R z:ℝ}(R0:0 < R)(Z:z∈Ioo (0:ℝ) R)(φ:ℝ):
    sqrt (induced (log R) (polar R z) φ 0 (polarVel R z)).det=R/z^2:=by
  obtain ⟨T,U⟩:=polar_angles R0 Z
  have P:0 < z/R:=div_pos Z.1 R0
  have Q:z/R<1:=(div_lt_one R0).2 Z.2
  have D:0 < 1-(z/R)^2:=by nlinarith [mul_pos (sub_pos.mpr Q) (show 0<1+z/R by positivity)]
  have V:0<polarVel R z:=by unfold polarVel;positivity
  rw [density T U,zero_pow (by decide : 2≠0),zero_add,sqrt_sq V.le]
  unfold f polar polarVel
  rw [cos_arcsin,sin_arcsin (by linarith : -1≤z/R) Q.le]
  have H:sqrt (R^2*(R^2)⁻¹-z^2*(R^2)⁻¹)≠0:=by
    rw [show R^2*(R^2)⁻¹-z^2*(R^2)⁻¹=1-(z/R)^2 by field_simp [R0.ne'] <;>ring]
    exact (sqrt_pos.2 D).ne'
  field_simp [R0.ne',Z.1.ne',(sqrt_pos.2 D).ne'] <;> ring_nf <;> simp [H]
def x(R z φ:ℝ):ℝ:=radius R z*cos φ
def y(R z φ:ℝ):ℝ:=radius R z*sin φ
def planeSq(R T z r φ ψ:ℝ):ℝ:=(x R z φ-x T r ψ)^2+(y R z φ-y T r ψ)^2
def F(R T z r φ ψ:ℝ):ℝ:=z^2+r^2+planeSq R T z r φ ψ
theorem radius_sq {R z:ℝ}(R0:0 < R)(Z:z∈Ioo (0:ℝ) R): (radius R z)^2=R^2-z^2:=by
  unfold radius;rw [sq_sqrt];nlinarith [mul_pos (sub_pos.mpr Z.2) (add_pos R0 Z.1)]
theorem F_bound {R T z r φ ψ:ℝ}(R0:0 < R)(T0:0 < T)(Z:z∈Ioo (0:ℝ) R)(U:r∈Ioo (0:ℝ) T):
    0≤F R T z r φ ψ ∧ F R T z r φ ψ≤2*(R^2+T^2):=by
  constructor
  · unfold F planeSq;positivity
  have A:(x R z φ)^2+(y R z φ)^2=R^2-z^2:=by
    unfold x y
    rw [←radius_sq R0 Z]
    linear_combination (radius R z)^2*(sin_sq_add_cos_sq φ)
  have B:(x T r ψ)^2+(y T r ψ)^2=T^2-r^2:=by
    unfold x y
    rw [←radius_sq T0 U]
    linear_combination (radius T r)^2*(sin_sq_add_cos_sq ψ)
  unfold F planeSq
  nlinarith only [A,B,sq_nonneg (x R z φ+x T r ψ),sq_nonneg (y R z φ+y T r ψ),sq_nonneg z,sq_nonneg r]
def ebar(R T z r φ ψ e:ℝ):ℝ:=1+e^2*F R T z r φ ψ
def bbar(z r e:ℝ):ℝ:=2*e^2*z*r
def dbar(R T z r φ ψ e:ℝ):ℝ:=
  (ebar R T z r φ ψ e-bbar z r e)*(ebar R T z r φ ψ e+bbar z r e)
theorem gaps(R T z r φ ψ e:ℝ):
    1≤ebar R T z r φ ψ e-bbar z r e ∧ 1≤ebar R T z r φ ψ e+bbar z r e:=by
  have H:0≤planeSq R T z r φ ψ:=by unfold planeSq;positivity
  unfold ebar bbar F
  constructor
  · nlinarith only [mul_nonneg (sq_nonneg e) (add_nonneg (sq_nonneg (z-r)) H)]
  · nlinarith only [mul_nonneg (sq_nonneg e) (add_nonneg (sq_nonneg (z+r)) H)]
theorem dbar_bound(R T z r φ ψ e:ℝ):1≤dbar R T z r φ ψ e:=by
  obtain ⟨P,Q⟩:=gaps R T z r φ ψ e
  unfold dbar
  nlinarith [mul_le_mul P Q (by norm_num : 0≤(1:ℝ)) (by linarith : 0≤ebar R T z r φ ψ e-bbar z r e)]
def scaled(R T z r φ ψ e:ℝ):ℝ:=
  R*T/(2*π^2)*ebar R T z r φ ψ e/(dbar R T z r φ ψ e*sqrt (dbar R T z r φ ψ e))
theorem zero_value(R T z r φ ψ:ℝ):scaled R T z r φ ψ 0=R*T/(2*π^2):=by simp [scaled,dbar,ebar,bbar]
theorem zero_cont(R T z r φ ψ:ℝ):ContinuousAt (scaled R T z r φ ψ) 0:=by
  unfold scaled dbar ebar bbar
  fun_prop (disch:=norm_num)
#print axioms disk_area
#print axioms F_bound
#print axioms gaps
end AdS5CFT4.Localization.DiskPairKernel
