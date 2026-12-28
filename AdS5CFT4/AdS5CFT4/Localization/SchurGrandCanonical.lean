import AdS5CFT4.Localization.SchurGrandExtract
import AdS5CFT4.Localization.SchurGasTheta
/-! Bind the independent actual theta coefficient calculation
to the original measured U(N) Schur gas. The precise grand
theta identity (Bourdier--Drukker--Felix Eq.12,14) and its
nonzero theta4 divisor are named physical/mathematical inputs.
Both sides have genuine Taylor series, and equality of all
coefficients is proved by analytic uniqueness, not stipulated. -/
noncomputable section
open Real Filter Finset Set
open scoped Topology NNReal
namespace AdS5CFT4.Localization.SchurGrand
open SchurGas

def scalarSeries(a:ℕ→ℝ):FormalMultilinearSeries ℝ ℝ ℝ:=
    FormalMultilinearSeries.ofScalars ℝ a

theorem scalar_radius{a:ℕ→ℝ}(A:Summable (fun n=>|a n|)):
    1≤(scalarSeries a).radius:=by
  have H:Summable (fun n=>‖scalarSeries a n‖*((1:ℝ≥0):ℝ)^n):=by
    simpa [scalarSeries,FormalMultilinearSeries.ofScalars_norm,Real.norm_eq_abs] using A
  simpa using (scalarSeries a).le_radius_of_summable_norm H

theorem scalar_unique{a b:ℕ→ℝ}(A:Summable (fun n=>|a n|))(B:Summable (fun n=>|b n|))
    (E:∀x:ℝ,|x|≤1→(∑'n,a n*x^n)=∑'n,b n*x^n):a=b:=by
  have AP:0<(scalarSeries a).radius:=lt_of_lt_of_le (by norm_num) (scalar_radius A)
  have BP:0<(scalarSeries b).radius:=lt_of_lt_of_le (by norm_num) (scalar_radius B)
  have H:∀ᶠ x:ℝ in 𝓝 0,(scalarSeries a).sum x=(scalarSeries b).sum x:=by
    have F:∀ᶠ x:ℝ in 𝓝 0,|x|<1:=by
      have V:IsOpen {x:ℝ | |x|<1}:=isOpen_lt continuous_abs continuous_const
      exact V.mem_nhds (by simp)
    filter_upwards [F] with x X
    change FormalMultilinearSeries.ofScalarsSum a x=FormalMultilinearSeries.ofScalarsSum b x
    simp only [FormalMultilinearSeries.ofScalars_sum_eq,smul_eq_mul]
    exact E x X.le
  have Q:=((scalarSeries a).hasFPowerSeriesOnBall AP).hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    ((scalarSeries b).hasFPowerSeriesOnBall BP).hasFPowerSeriesAt H
  exact FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ Q

def parityDelta(r:ℝ)(n:ℕ):ℝ:=if n%2=0 then 1 else oddDelta r
def theta4R(q:ℝ):ℝ:=1+2*∑'n:ℕ,(-1:ℝ)^(n+1)*q^((n+1)^2)
def grandCoeff(r:ℝ)(n:ℕ):ℝ:=theta4R (r^2)*(spectralCanonical n r/parityDelta r n)
def measuredIndex(u:ℝ)(n:ℕ):ℝ:=
    spectralCanonical n (u^2)/(parityDelta (u^2) n*u^(n^2))

lemma odd_delta_pos{r:ℝ}(R:0<r)(R1:r<1):0<oddDelta r:=by
  unfold oddDelta
  have E:0<r^2:=pow_pos R _
  have F:r^2<1:=pow_lt_one₀ R.le R1 (by decide)
  exact div_pos (mul_pos (by positivity) (theta2_pos E F)) (theta3_pos E)

lemma parity_pos{r:ℝ}(R:0<r)(R1:r<1)(n:ℕ):0<parityDelta r n:=by
  unfold parityDelta
  split <;>simp [odd_delta_pos R R1]

lemma spec_bound{r:ℝ}(R:0<r)(R1:r<1)(n:ℕ):
    spectralCanonical n r≤(total r)^n/n.factorial:=by
  unfold spectralCanonical
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (occupation_summable n R R1).tsum_le_of_sum_le (all_finite_bound n R R1)

theorem canonical_abs{r:ℝ}(R:0<r)(R1:r<1):Summable (fun n=>|grandCoeff r n|):=by
  let C:=max 1 (oddDelta r)⁻¹
  have Cp:0<C:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply ((Real.summable_pow_div_factorial (total r)).mul_left (|theta4R (r^2)| * C)).of_nonneg_of_le
      (fun _=>abs_nonneg _)
  intro n
  have V:0<spectralCanonical n r:=canonical_positive n R R1
  have W:0<parityDelta r n:=parity_pos R R1 n
  have E:(parityDelta r n)⁻¹≤C:=by
    unfold parityDelta C
    split
    · simpa using le_max_left (1:ℝ) (oddDelta r)⁻¹
    · exact le_max_right _ _
  unfold grandCoeff
  rw [abs_mul,abs_of_pos (div_pos V W),div_eq_mul_inv]
  calc _≤|theta4R (r^2)| *((total r)^n/n.factorial*C):=by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact mul_le_mul (spec_bound R R1 n) E (inv_nonneg.mpr W.le) (by have:=V.le.trans (spec_bound R R1 n);exact this)
       _=_:=by ring

/-- The actual measured gas, with specified grand theta identity.
The equality on real small fugacity is independent input from
the Jacobi product; all-order coefficient extraction above is
independent, including all analytical exchanges. -/
theorem measured_all_orders{u:ℝ}(U:0<u)(U1:u<1){N:ℕ}(NN:0<N)
    (Theta:∀x:ℝ,|x|≤1→thetaGrand u x=∑'n,grandCoeff (u^2) n*x^n):
    theta4R (u^4)*measuredIndex u N=∑'n,correction (u^4) N n:=by
  have R:0<u^2:=by positivity
  have R1:u^2<1:=pow_lt_one₀ U.le U1 (by decide)
  have H:=scalar_unique (coeff_sum_abs U U1) (canonical_abs R R1) (fun x X=>(actual_theta_series U U1 X).symm.trans (Theta x X))
  have J:=congrFun H N
  rw [←actual_correction U U1 NN,J]
  unfold grandCoeff measuredIndex
  rw [show (u^2)^2=u^4 by ring]
  ring

#print axioms scalar_unique
#print axioms canonical_abs
#print axioms measured_all_orders
end AdS5CFT4.Localization.SchurGrand
