import AdS5CFT4.Localization.RamifiedTorusModular
import AdS5CFT4.Localization.RamifiedTorusFullHarmonic
/-! Actual full six-integer harmonic sum on rectangular T4, including the
one codimension-two surface. Its product factorization is derived from
the actual full curvature and an absolutely summable lattice. -/
noncomputable section
open Real Complex
namespace AdS5CFT4.Localization.RamifiedTorus
abbrev Triple := Pair×Pair×Pair
def pairAt (d x y a e : ℝ) (p : Pair) : ℂ := weight d x y a e p.1 p.2
def tripleWeight (r : Rect) (x y a e : ℝ) (p : Triple) : ℂ :=
  pairAt (rho r.A1 r.B1) x y a e p.1*
    (pairAt (rho r.A2 r.B2) x y 0 0 p.2.1*pairAt (rho r.A3 r.B3) x y 0 0 p.2.2)
def fullTheta (r : Rect) (x y a e : ℝ) : ℂ :=
  ∑' p : Triple, tripleWeight r x y a e p
theorem rho_pos {A B : ℝ} (hA : 0<A) (hB : 0<B) : 0<rho A B := by unfold rho;positivity
theorem triple_summable (r : Rect) {y : ℝ} (hy : 0<y) (x a e : ℝ) :
    Summable (fun p : Triple ↦ tripleWeight r x y a e p) := by
  have A : Summable (fun p : Pair ↦ ‖pairAt (rho r.A1 r.B1) x y a e p‖) :=
    weight_norm_summable (rho_pos r.A1_pos r.B1_pos) hy x a e
  have B : Summable (fun p : Pair ↦ ‖pairAt (rho r.A2 r.B2) x y 0 0 p‖) :=
    weight_norm_summable (rho_pos r.A2_pos r.B2_pos) hy x 0 0
  have C : Summable (fun p : Pair ↦ ‖pairAt (rho r.A3 r.B3) x y 0 0 p‖) :=
    weight_norm_summable (rho_pos r.A3_pos r.B3_pos) hy x 0 0
  have J := B.mul_of_nonneg C (fun _ ↦norm_nonneg _) (fun _ ↦norm_nonneg _)
  have K := A.mul_of_nonneg J (fun _ ↦norm_nonneg _) (fun _ ↦mul_nonneg (norm_nonneg _) (norm_nonneg _))
  apply Summable.of_norm
  simpa only [tripleWeight,norm_mul] using K
theorem full_factor (r : Rect) {y : ℝ} (hy : 0<y) (x a e : ℝ) :
    fullTheta r x y a e=theta (rho r.A1 r.B1) x y a e*
      (theta (rho r.A2 r.B2) x y 0 0*theta (rho r.A3 r.B3) x y 0 0) := by
  have B : Summable (fun p : Pair ↦ ‖pairAt (rho r.A2 r.B2) x y 0 0 p‖) :=
    weight_norm_summable (rho_pos r.A2_pos r.B2_pos) hy x 0 0
  have C : Summable (fun p : Pair ↦ ‖pairAt (rho r.A3 r.B3) x y 0 0 p‖) :=
    weight_norm_summable (rho_pos r.A3_pos r.B3_pos) hy x 0 0
  have J := B.mul_of_nonneg C (fun _ ↦norm_nonneg _) (fun _ ↦norm_nonneg _)
  have K : Summable (fun p : Pair×Pair ↦ pairAt (rho r.A2 r.B2) x y 0 0 p.1*
      pairAt (rho r.A3 r.B3) x y 0 0 p.2) := by
    apply Summable.of_norm;simpa only [norm_mul] using J
  have E : (∑'p:Pair×Pair,pairAt (rho r.A2 r.B2) x y 0 0 p.1*pairAt (rho r.A3 r.B3) x y 0 0 p.2)=
      theta (rho r.A2 r.B2) x y 0 0*theta (rho r.A3 r.B3) x y 0 0 := by
    rw [K.tsum_prod];simp_rw [tsum_mul_left];rw [tsum_mul_right];rfl
  unfold fullTheta
  rw [(triple_summable r hy x a e).tsum_prod]
  unfold tripleWeight
  simp_rw [tsum_mul_left,E]
  rw [tsum_mul_right]
  rfl
theorem actual_full_harmonic (r : Rect) {g : ℝ} (hg : 0<g) (θ a e : ℝ) :
    (∑' p : Triple,fullWeight r g θ a e p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)=
      fullTheta r (θ/(2*π)) (2*π/g) a e := by
  unfold fullTheta
  simp_rw [full_weight_split r hg]
  rfl
theorem full_S (r : Rect) {y : ℝ} (hy : 0<y) (x a e : ℝ) :
    fullTheta r (sx x y) (sy x y) e (-a)=(Real.sqrt (denom x y):ℂ)^3*fullTheta r x y a e := by
  have Y:0<sy x y:=div_pos hy (denom_pos x hy)
  rw [full_factor r Y,full_factor r hy]
  have J1 := theta_S (rho_pos r.A1_pos r.B1_pos) hy x a e
  have J2 := theta_S (rho_pos r.A2_pos r.B2_pos) hy x 0 0
  have J3 := theta_S (rho_pos r.A3_pos r.B3_pos) hy x 0 0
  simp only [neg_zero] at J2 J3
  rw [J1,J2,J3]
  ring
theorem full_T (r : Rect) {y : ℝ} (hy : 0<y) (x a e : ℝ) :
    fullTheta r (x+1) y a (e-a)=fullTheta r x y a e := by
  rw [full_factor r hy,full_factor r hy,theta_T]
  have J2:=theta_T (rho r.A2 r.B2) x y 0 0
  have J3:=theta_T (rho r.A3 r.B3) x y 0 0
  simp only [sub_zero] at J2 J3
  rw [J2,J3]
def normalizedFull (r : Rect) (x y a e : ℝ) : ℂ := (Real.sqrt y:ℂ)^3*fullTheta r x y a e
theorem normalized_full_S (r : Rect) {y : ℝ} (hy : 0<y) (x a e : ℝ) :
    normalizedFull r (sx x y) (sy x y) e (-a)=normalizedFull r x y a e := by
  unfold normalizedFull
  rw [full_S r hy]
  unfold sy
  rw [Real.sqrt_div hy.le]
  push_cast
  field_simp [(sqrt_pos.2 (denom_pos x hy)).ne']
  <;>ring
#print axioms actual_full_harmonic
#print axioms full_S
#print axioms normalized_full_S
end AdS5CFT4.Localization.RamifiedTorus
