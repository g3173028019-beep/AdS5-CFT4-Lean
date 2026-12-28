import AdS5CFT4.Localization.Filling
import AdS5CFT4.Localization.CanonicalMode
import AdS5CFT4.Localization.FermiGrandLimit
import AdS5CFT4.Localization.ExteriorCenter

/-! # Finite measurable canonical coefficient against its partition
The positive roots used by the mode estimate are actual Gaussian
compression eigenvalues. Both extreme coefficients come from the same
measured exterior integral; the determinant charge is not dropped. -/
open Real Set Filter MeasureTheory Matrix Polynomial Finset
open scoped Topology Matrix BigOperators
noncomputable section
namespace AdS5CFT4.Localization.CanonicalObservable
open FermiSpectrum ExteriorWilson
local notation "Ccoef" => CanonicalCoefficients.c

theorem eig_positive (N : ℕ) (t : ℝ) (j : Fin N) : 0<eig N t j := by
  by_contra! bad
  have q : (∫ x,rotate N t j x^2*exp (t*x) ∂stdGaussian)=0 :=
    (actual_mean ..).trans (le_antisymm bad (eig_nonneg ..))
  have z := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall
    (fun x : ℝ ↦ mul_nonneg (sq_nonneg (rotate N t j x)) (exp_pos (t*x)).le)) (rotated_source N t t j).1).mp q
  have m : (∫ x,rotate N t j x^2 ∂stdGaussian)=0 := by
    calc
      _ = ∫ _x : ℝ,(0:ℝ) ∂stdGaussian := by
        apply integral_congr_ae;filter_upwards [z] with x h
        exact (mul_eq_zero.mp h).resolve_right (exp_pos _).ne'
      _ = 0 := by simp
  linarith [(mass_one N t j).2]

theorem product_gen (N : ℕ) (t : ℝ) : generating N t=CanonicalCoefficients.poly N (eig N t) := by
  apply Polynomial.funext;intro y
  rw [determinant_generating,←Polynomial.coe_evalRingHom,RingHom.map_det]
  have M : Matrix.map (1+(Polynomial.X:ℝ[X]) • (occupied N t).map Polynomial.C)
      (Polynomial.evalRingHom y) = 1+y • occupied N t := by
    ext i j;by_cases eq : i=j <;> simp [Matrix.one_apply,eq] <;> ring
  change ((1+(Polynomial.X:ℝ[X]) • (occupied N t).map Polynomial.C).map (Polynomial.evalRingHom y)).det=_
  rw [M,det_fugacity]
  change _=(CanonicalCoefficients.poly N (eig N t)).eval y
  simp only [CanonicalCoefficients.poly,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  apply prod_congr rfl;intro i _;ring

theorem partition_eval (N : ℕ) (t : ℝ) (y : ℝ) :
    (generating N t).eval y = ∏ i : Fin N,(1+y*eig N t i) := by
  rw [product_gen];simp only [CanonicalCoefficients.poly,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  apply prod_congr rfl;intro i _;ring

theorem identified (N k : ℕ) (t : ℝ) : Ccoef N (eig N t) k=extU N k t := by
  rw [CanonicalCoefficients.c_coeff,←product_gen,generating_coeff]

theorem ext_pos {N k : ℕ} (h : k≤N) (t : ℝ) : 0<extU N k t := by
  rw [←identified];exact CanonicalCoefficients.interior_pos N _ (eig_positive N t) _ (by omega) (by omega)

theorem top_one_le {N : ℕ} (hn : 0<N) (t : ℝ) : 1≤extU N N t := by
  have h := exterior_SU_factor hn N t
  rw [determinant_SU N hn] at h
  have e : exp (-((N:ℝ)*t)^2/(2*N))≤1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  calc
    _ = _ := h
    _ ≤ 1*extU N N t := mul_le_mul_of_nonneg_right e (ext_pos le_rfl t).le
    _ = _ := one_mul _

def orbit (N : ℕ) (u : ℝ) := sqrt (u/N)
def potential (N k : ℕ) (u z : ℝ) :=
  annealed N (orbit N u) (exp z)/N-filling N k*z
def rate (N k : ℕ) (u : ℝ) := log (extU N k (orbit N u))/N

theorem log_term {N k : ℕ} (hk : k≤N) (t z : ℝ) :
    log (extU N k t)+(k:ℝ)*z ≤ annealed N t (exp z) := by
  have h := CanonicalCoefficients.term_le_partition _ (eig_nonneg N t) (exp_pos z).le hk
  rw [identified,←partition_eval] at h
  have q := log_le_log (mul_pos (ext_pos hk t) (pow_pos (exp_pos _) _)) h
  rwa [log_mul (ext_pos hk t).ne' (pow_pos (exp_pos _) _).ne',log_pow,log_exp] at q

theorem coefficient_le {N k : ℕ} (hk : k≤N) (u z : ℝ) : rate N k u≤potential N k u z := by
  have H := div_le_div_of_nonneg_right (log_term hk (orbit N u) z) (Nat.cast_nonneg N : (0:ℝ)≤N)
  unfold rate potential filling;linarith only [H, show (log (extU N k (orbit N u))+(k:ℝ)*z)/N=
    log (extU N k (orbit N u))/N+(k:ℝ)/N*z by ring]

theorem mode_upper {N k : ℕ} (hk : 0<k) (hkn : k≤N) (u : ℝ) :
    ∃ z : ℝ,potential N k u z≤rate N k u+log (N+1:ℝ)/N := by
  let t := orbit N u
  obtain ⟨y,hy,h⟩ := CanonicalCoefficients.coefficient_mode hk hkn _ (eig_positive N t)
  rw [identified,←partition_eval] at h
  have pos : 0<(generating N t).eval y := by
    rw [partition_eval];exact prod_pos (fun i _ ↦ by positivity [eig_positive N t i])
  have q := log_le_log pos h
  rw [log_mul (by positivity) (mul_pos (ext_pos hkn t) (pow_pos hy _)).ne',
    log_mul (ext_pos hkn t).ne' (pow_pos hy _).ne',log_pow] at q
  have h' := div_le_div_of_nonneg_right q (Nat.cast_nonneg N : (0:ℝ)≤N)
  refine ⟨log y,?_⟩
  unfold potential rate filling annealed;rw [exp_log hy]
  change log ((generating N t).eval y)/N-((k:ℝ)/N)*log y≤log (extU N k t)/N+log (N+1:ℝ)/N
  linarith only [h',show (log ((N:ℝ)+1)+(log (extU N k t)+(k:ℝ)*log y))/N=
    log (extU N k t)/N+log (N+1:ℝ)/N+(k:ℝ)/N*log y by ring]
#print axioms mode_upper
end AdS5CFT4.Localization.CanonicalObservable
