import AdS5CFT4.Localization.LargeChargeBarnesVacuum
/-! Original rank-two zero-instanton mass curvature root sum in the
tracefree Hermitian model (ordered roots as in MassAction.insert).
The actual eigenvalue pair gives the exact radial reduction and
the connected vacuum subtraction vanishes in the shrinking-coupling
limit. Supersymmetric identification with the integrated maximal-
trace correlator is the physical mixed-Ward input, not a new QFT proof. -/
noncomputable section
open Real Complex Matrix Finset Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeRadial
open MassKernel JanusGaugeFrame SphereBridge
def eigen(u:SU 2)(i:Fin 2):ℝ:=(hermitian u).eigenvalues i
def actualMassInsertion(t:ℝ)(u:SU 2):ℝ:=
  ∑i:Fin 2,∑j:Fin 2,kernel (t*(eigen u i-eigen u j))
lemma eigen_pair(u:SU 2):eigen u 0+eigen u 1=0:=by
  have E:=trace_pow_eigensum (matrix u) (hermitian u) 1
  rw [pow_one,traceless,Fin.sum_univ_two] at E
  simp only [pow_one] at E
  symm
  exact_mod_cast E
lemma eigen_square(u:SU 2):eigen u 0^2+eigen u 1^2=‖u‖^2:=by
  have E:=trace_pow_eigensum (matrix u) (hermitian u) 2
  rw [pow_two (matrix u),trace_square,Fin.sum_univ_two] at E
  exact_mod_cast E.symm
lemma gap_sq(u:SU 2):(eigen u 0-eigen u 1)^2=(Real.sqrt 2*‖u‖)^2:=by
  have H:=eigen_pair u
  have E:=eigen_square u
  rw [mul_pow,Real.sq_sqrt (by norm_num: (0:ℝ) ≤ 2)]
  nlinarith [sq_nonneg (eigen u 0+eigen u 1),congrArg (fun z:ℝ↦z^2) H]
def source(c:ℝ)(j:ℕ):ℝ:=c/(Real.sqrt 2*Real.sqrt (j:ℝ))
lemma gap_arg(c:ℝ){j:ℕ}(J:0<j)(u:SU 2):
    kernel (source c j*(eigen u 0-eigen u 1))=kernel (radialArg c j u):=by
  have H:=sq_eq_sq_iff_eq_or_eq_neg.mp (gap_sq u)
  have E:source c j*(Real.sqrt 2*‖u‖)=radialArg c j u:=by
    unfold source radialArg
    rw [Real.sqrt_mul (by positivity),Real.sqrt_inv,Real.sqrt_sq (norm_nonneg _)]
    field_simp [show Real.sqrt (2:ℝ)≠0 by positivity,show Real.sqrt (j:ℝ)≠0 by positivity]
  rcases H with H|H
  · rw [H,E]
  · rw [H,mul_neg,kernel_even,E]
theorem actual_insertion(c:ℝ){j:ℕ}(J:0<j)(u:SU 2):
    actualMassInsertion (source c j) u=2*kernel (radialArg c j u):=by
  unfold actualMassInsertion
  simp only [Fin.sum_univ_two,sub_self,mul_zero,kernel_zero,zero_add,add_zero]
  rw [show eigen u 1-eigen u 0= -(eigen u 0-eigen u 1) by ring,mul_neg,kernel_even,gap_arg c J]
  ring
def connectedPhysical(c:ℝ)(j:ℕ):ℝ:=
  (∫u:SU 2,stateDensity j u*actualMassInsertion (source c j) u)-
  (∫u:SU 2,stateDensity 0 u*actualMassInsertion (source c j) u)
theorem connected_physical_limit(c:ℝ):
    Tendsto (connectedPhysical c) atTop (𝓝 (2*(∑'m:ℕ,limitingRow m c))):=by
  have H:=(connected_barnes_limit (N:=2) (by decide) c).const_mul 2
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j J
  unfold connectedPhysical
  simp_rw [actual_insertion c J,show ∀a b:ℝ,a*(2*b)=2*(a*b) by intros;ring]
  rw [integral_const_mul,integral_const_mul]
  change 2*(barnesAverage (N:=2) c j-vacuumBarnes (N:=2) c j)=
    2*barnesAverage (N:=2) c j-2*vacuumBarnes (N:=2) c j
  ring
#print axioms actual_insertion
#print axioms connected_physical_limit
end AdS5CFT4.Localization.LargeChargeRadial
