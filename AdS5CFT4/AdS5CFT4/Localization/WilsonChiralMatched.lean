import AdS5CFT4.Localization.WilsonChiralFinite
import AdS5CFT4.Localization.WilsonChiralBessel
import AdS5CFT4.Localization.WilsonChiralDisk
/-! # Finite-rank line/local OPE, its actual rank limit and a separate disk
Fixed null scalar polarization u=(e₁+i e₂)/√2. Thus the normalized J=2
spherical harmonic contributes 1/2, not one. The rank limit precedes the
string-tension limit; the first finite strong-coupling correction is a
result for the Gaussian integral, not a claimed disk fluctuation determinant. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WilsonChiralMatched
open ChiralQuadratic WilsonChiralFinite WilsonGenus WilsonChiralBessel

def planar (u : ℝ) := 2*u*besselSlope u/besselRatio u/√2

theorem closed {N : ℕ} (n : 0<N) {u : ℝ} (hu : 0<u) :
    (N:ℝ)*ratio N (√(u/N))=
      (N:ℝ)/√(2*d N)*(2*u*((1/(N:ℝ))/2-(1/(N:ℝ))^2/2+
        (assocSlope N (u/N)/(N:ℝ)^2)/(associatedAtNeg N (u/N)/N))) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast n
  let t := √(u/(N:ℝ))
  have ht : 0<t := sqrt_pos.mpr (div_pos hu hn)
  have E (s : ℝ) : wilsonSU N s=exp (-s^2/(2*N))*sourceLoop N (s^2) := by
    rw [wilsonSU_factor N n,wilson_associated,sourceLoop]
  have D := (sourceSULogSlope n (sq_pos_of_pos ht)).comp t ((hasDerivAt_id' t).fun_pow 2)
  have H : (fun s ↦log (wilsonSU N s))=
      (fun z ↦log (exp (-z/(2*N))*sourceLoop N z)) ∘ (fun s : ℝ ↦s^2) := by funext s;rw [E];rfl
  have ht2 : t^2=u/N := sq_sqrt (div_nonneg hu.le hn.le)
  have A := (assoc_positive n (div_nonneg hu.le hn.le)).ne'
  change (N:ℝ)*ratio N t=_
  rw [relative n,H,D.deriv]
  simp only [Function.comp_apply,ht2,Pi.pow_apply,pow_one,Nat.cast_ofNat,Nat.reduceSub,mul_one]
  field_simp (disch := first | exact A | positivity)
  ring_nf
  simp only [ht2];field_simp (disch := positivity) <;> ring

theorem gaussian_norm {N : ℕ} (n : 2≤N) :
    (N:ℝ)/√(2*d N)=1/√(2*(1-(1/(N:ℝ))^2)) := by
  have hn : (2:ℝ)≤N := by exact_mod_cast n
  have pos : 0<(N:ℝ) := by linarith
  have rhs : 0<1-(1/(N:ℝ))^2 := by
    have a : 0<1/(N:ℝ) := by positivity
    have b : 1/(N:ℝ)<1 := (div_lt_one pos).2 (by linarith)
    nlinarith [mul_pos (sub_pos.mpr b) (add_pos a zero_lt_one)]
  have C : √(2*d N)=(N:ℝ)*√(2*(1-(1/(N:ℝ))^2)) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow,sq_sqrt (by unfold d;nlinarith : 0≤2*d N),sq_sqrt (by positivity : 0≤2*(1-(1/(N:ℝ))^2))]
    unfold d;field_simp <;> ring
  rw [C];field_simp (disch := positivity)

theorem bpos {u:ℝ} (hu:0≤u) : 0<besselRatio u := by
  have E := planarL_pos (2*√u)
  simpa only [planarL,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),semicircle_laplace,sq_sqrt hu] using E

theorem measured_planar {u : ℝ} (hu : 0<u) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)*ratio N (√(u/N))) atTop (𝓝 (planar u)) := by
  have I := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have S := slopes hu.le
  have D := (S.1.div S.2 (bpos hu.le).ne')
  have Z := ((I.div_const 2).sub ((I.pow 2).div_const 2)).add D
  have K := (tendsto_const_nhds (x:=(1:ℝ))).div
    ((((I.pow 2).const_sub 1).const_mul (2:ℝ)).sqrt) (by norm_num)
  have F := K.mul (Z.const_mul (2*u))
  have T := F.congr' (show (fun N : ℕ ↦ (1/√(2*(1-(1/(N:ℝ))^2)))*
        (2*u*((1/(N:ℝ))/2-(1/(N:ℝ))^2/2+(assocSlope N (u/N)/(N:ℝ)^2)/(associatedAtNeg N (u/N)/N)))) =ᶠ[atTop]
        fun N ↦(N:ℝ)*ratio N (√(u/N)) from by
    filter_upwards [eventually_ge_atTop 2] with N n
    rw [closed (by omega) hu,gaussian_norm n])
  convert T using 1
  simp [planar];ring

theorem planar_response {lam : ℝ} (h : 0<lam) :
    planar (lam/4)=(4*π^2/√2)*circleResponse (fun l ↦besselRatio (l/4)) lam := by
  have g := (bessel_hasDeriv (show 0<lam/4 by positivity)).comp lam ((hasDerivAt_id' lam).div_const 4)
  have G := g.log (bpos (show 0≤lam/4 by positivity)).ne'
  change HasDerivAt (fun l ↦log (besselRatio (l/4))) _ lam at G
  rw [circleResponse,G.deriv];simp only [Function.comp_apply,planar]
  field_simp (disch := first | exact (bpos (show 0≤lam/4 by positivity)).ne' | positivity) <;> ring

/-- The independent hemispherical KK vertex gives the leading coefficient
√(2λ)/2. The additive first gauge correction survives its subtraction. -/
theorem strong_subtracted :
    Tendsto (fun lam : ℝ ↦planar (lam/4) - √(2*lam)/2) atTop (𝓝 (-3/(2*√2))) := by
  have H := planar_response_strong.const_mul (4*π^2/√2)
  have E : 4*π^2/√2*(-3/(8*π^2))= -3/(2*√2) := by field_simp (disch := positivity);ring
  rw [E] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam h
  rw [planar_response h,Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
  field_simp (disch := positivity)
  rw [Real.sq_sqrt (by norm_num : 0≤(2:ℝ))];ring

#print axioms measured_planar
#print axioms strong_subtracted
end AdS5CFT4.Localization.WilsonChiralMatched



