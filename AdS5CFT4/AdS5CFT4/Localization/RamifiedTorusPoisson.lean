import AdS5CFT4.Localization.RamifiedTorusTheta
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
/-! Actual Poisson sum of the original ramified integer flux with an
arbitrary real magnetic/electric shift and rectangular metric. The
transformed sum is independently summable from the row norm bound. -/
noncomputable section
open Real Complex Filter
open scoped Topology
namespace AdS5CFT4.Localization.RamifiedTorus
theorem poisson_row {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) (m : ℤ) :
    (∑'n:ℤ,weight d x y a e m n)=((Real.sqrt (y/d))⁻¹:ℝ)*
        (∑'n:ℤ,(dualWeight d x y a e (m,n):ℂ)) := by
  let c:=y/d
  let M:ℝ:=(m:ℝ)-a
  let v:ℝ:=x*M-e
  have C : 0<c := by unfold c;positivity
  have H:=Complex.tsum_exp_neg_quadratic (a:=(c:ℂ)) (by simpa using C)
    (Complex.I*(v:ℂ))
  have L (n:ℤ):weight d x y a e m n=
      (Real.exp (-π*y*d*M^2):ℂ)*Complex.exp (-π*(c:ℂ)*(n:ℂ)^2+2*π*(Complex.I*(v:ℂ))*(n:ℂ)):=by
    unfold weight c v M
    rw [Complex.ofReal_exp,←Complex.exp_add];congr 1;push_cast;rw [div_eq_mul_inv];ring
  have J : Complex.I*(Complex.I*(v:ℂ))= -(v:ℂ):=by ring_nf;rw [Complex.I_sq];ring
  have R (n:ℤ):Complex.exp (-π/(c:ℂ)*((n:ℂ)+Complex.I*(Complex.I*(v:ℂ)))^2)=
      (Real.exp (-π/c*((n:ℝ)-v)^2):ℂ):=by
    rw [J,Complex.ofReal_exp];congr 1;push_cast;ring
  have S:(c:ℂ)^(1/2:ℂ)=(Real.sqrt c:ℂ):=by
    rw [Real.sqrt_eq_rpow]
    simpa using (Complex.ofReal_cpow C.le (1/2:ℝ)).symm
  simp_rw [L]
  rw [tsum_mul_left,H,S]
  simp_rw [R]
  have E(n:ℤ):(Real.exp (-π*y*d*M^2):ℂ)*
    (Real.exp (-π/c*((n:ℝ)-v)^2):ℂ)=(dualWeight d x y a e (m,n):ℂ):=by
    unfold dualWeight c M v
    rw [←Complex.ofReal_mul,←Real.exp_add];congr 2
    field_simp [hd.ne',hy.ne'];ring
  simp only [Complex.ofReal_inv,one_div]
  change _=((Real.sqrt c:ℝ):ℂ)⁻¹*_
  rw [←mul_assoc,mul_comm (Real.exp _ :ℂ),mul_assoc,←tsum_mul_left]
  simp_rw [E]
theorem dual_summable {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    Summable (dualWeight d x y a e) := by
  apply (summable_prod_of_nonneg (fun _ ↦ Real.exp_nonneg _)).mpr
  refine ⟨gauss_row_summable hd hy x a e,?_⟩
  obtain ⟨A,B⟩ := (summable_prod_of_nonneg (fun p : Pair ↦ norm_nonneg (weight d x y a e p.1 p.2))).mp
    (weight_norm_summable hd hy x a e)
  have C : Summable (fun m : ℤ ↦ ‖∑'n:ℤ,weight d x y a e m n‖) :=
    B.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ norm_tsum_le_tsum_norm (A m))
  have P : 0<Real.sqrt (y/d) := sqrt_pos.2 (div_pos hy hd)
  apply (C.mul_left (Real.sqrt (y/d))).congr
  intro m
  rw [poisson_row hd hy,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr P.le),←Complex.ofReal_tsum,Complex.norm_real]
  have Q : 0≤∑' n:ℤ, dualWeight d x y a e (m,n) := tsum_nonneg (fun _ ↦ Real.exp_nonneg _)
  rw [Real.norm_of_nonneg Q]
  field_simp [P.ne']
  apply tsum_congr;intro n;unfold dualWeight;congr 1;ring
theorem poisson_theta {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    theta d x y a e=((Real.sqrt (y/d))⁻¹:ℝ)*(dualTheta d x y a e:ℂ) := by
  unfold theta dualTheta
  rw [(weight_summable hd hy x a e).tsum_prod]
  simp_rw [poisson_row hd hy]
  rw [tsum_mul_left,(dual_summable hd hy x a e).tsum_prod]
  simp_rw [Complex.ofReal_tsum]
#print axioms poisson_row
#print axioms dual_summable
#print axioms poisson_theta
end AdS5CFT4.Localization.RamifiedTorus
