import AdS5CFT4.Localization.LatitudeCylinderContour
import AdS5CFT4.Localization.LatitudeCylinderLaplace
/-! # Distinct latitude cylinder: strong source leading coefficient
The true angular estimates are uniform in Fourier degree, allowing
Tannery dominated summation with the geometrical positive gap |r|<1.
For opposite orientation r<0 the same proof preserves the negative
prefactor. No coincident r→1/strong-coupling joint limit is taken.
-/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.LatitudeCylinder
def strongScaled(r w v:ℝ):ℝ:=w*v*exp (-2*(w^2+v^2))*cylinderSeries r (w^2) (v^2)
def strongTerm(r w v:ℝ)(d:ℕ):ℝ:=(d:ℝ)*r^d*scaled w d*scaled v d
theorem true_scaled_series(r w v:ℝ):strongScaled r w v=∑'d:ℕ,strongTerm r w v d:=by
  unfold strongScaled cylinderSeries
  rw [←tsum_mul_left]
  apply tsum_congr
  intro d
  unfold strongTerm scaled
  rw [show -2*(w^2+v^2)= -2*w^2 + -(2*v^2) by ring,exp_add]
  ring
theorem scaled_term_bound{r w v:ℝ}(W:0<w)(V:0<v)(d:ℕ):
    ‖strongTerm r w v d‖≤uniformC^2*((d:ℝ)*|r|^d):=by
  unfold strongTerm
  rw [norm_mul,norm_mul,norm_mul,Real.norm_natCast,norm_pow,Real.norm_eq_abs r]
  have H:=mul_le_mul (scaled_bound W d) (scaled_bound V d) (norm_nonneg _) uniform_nonneg
  rw [pow_two]
  nlinarith [mul_le_mul_of_nonneg_left H (show 0≤(d:ℝ)*|r|^d by positivity)]
theorem scaled_term_limit{r a b:ℝ}(A:0<a)(B:0<b)(d:ℕ):
    Tendsto (fun t:ℝ↦strongTerm r (a*t) (b*t) d) atTop
      (𝓝 ((d:ℝ)*r^d*(1/(2*sqrt π))^2)):=by
  have C:= (scaled_limit d).comp (tendsto_id.const_mul_atTop A)
  have D:= (scaled_limit d).comp (tendsto_id.const_mul_atTop B)
  convert ((C.const_mul ((d:ℝ)*r^d)).mul D) using 1 <;> simp [strongTerm,pow_two] <;> ring
theorem distinct_strong{r a b:ℝ}(R:|r|<1)(A:0<a)(B:0<b):
    Tendsto (fun t:ℝ↦strongScaled r (a*t) (b*t)) atTop (𝓝 (r/(4*π*(1-r)^2))) :=by
  have H:Summable (fun d:ℕ↦uniformC^2*((d:ℝ)*|r|^d)):=
    (hasSum_coe_mul_geometric_of_norm_lt_one (r:=|r|) (by rwa [Real.norm_of_nonneg (abs_nonneg _)])).summable.mul_left _
  have J:=tendsto_tsum_of_dominated_convergence H (scaled_term_limit (r:=r) A B) (show ∀ᶠt:ℝ in atTop,∀d:ℕ,
    ‖strongTerm r (a*t) (b*t) d‖≤uniformC^2*((d:ℝ)*|r|^d) by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with t T d
      exact scaled_term_bound (mul_pos A (by positivity)) (mul_pos B (by positivity)) d)
  simp_rw [←true_scaled_series] at J
  rw [tsum_mul_right,tsum_coe_mul_geometric_of_norm_lt_one (show ‖r‖<1 by exact R)] at J
  have E:r/(1-r)^2*(1/(2*sqrt π))^2=r/(4*π*(1-r)^2):=by
    have P:=sq_sqrt pi_pos.le
    have N:1-r≠0:=by
      intro E
      have X:=le_abs_self r
      linarith
    field_simp
    rw [P];ring
  rwa [E] at J
theorem difference_sign{r:ℝ}(R:|r|<1):
    (r/(4*π*(1-r)^2)>0 ↔ 0<r)∧(r/(4*π*(1-r)^2)<0 ↔ r<0):=by
  have N:1-r≠0:=by
    intro E
    have X:=le_abs_self r
    linarith
  have H:0<4*π*(1-r)^2:=by positivity
  exact ⟨div_pos_iff_of_pos_right H,by simpa only [zero_mul] using (div_lt_iff₀ H : r / (4*π*(1-r)^2)<0 ↔ r<0*(4*π*(1-r)^2))⟩
#print axioms true_scaled_series
#print axioms distinct_strong
#print axioms difference_sign
end AdS5CFT4.Localization.LatitudeCylinder
