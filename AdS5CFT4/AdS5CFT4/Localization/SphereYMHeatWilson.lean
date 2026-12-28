import AdS5CFT4.Localization.SphereYMHeatNormalize

/-! Exact zero-flux compact U(N) sphere fundamental Wilson loop, at
strictly positive heat time, and its analytic zero-sector continuation
to the independent 4d localized Hermitian Wilson model.
-/
noncomputable section
open MeasureTheory Polynomial Finset Matrix Real Complex
namespace AdS5CFT4.Localization.SphereYMHeat

def zeroPartition (N : ℕ) (A : ℝ) : ℝ := zeroIntegral A (0:cartan N) 0 / N.factorial

theorem zeroPartition_value (N : ℕ) {A : ℝ} (H : 0<A) :
    zeroPartition N A = zeroPrefactor N A * normProduct N := by
  rw [zeroPartition,zero_rescale H]
  simp only [smul_zero]
  rw [unit_eq_partition,partition_exact]
  have E : (N.factorial:ℝ)≠0 := by positivity
  field_simp [E]

theorem zeroPartition_pos (N : ℕ) {A : ℝ} (H : 0<A) :
    0<zeroPartition N A := by rw [zeroPartition_value N H]; exact mul_pos (zeroPrefactor_pos N H) (normProduct_pos N)

def zeroWilson {N : ℕ} (alpha beta : ℝ) : ℝ :=
  Real.exp (-(alpha*beta/(alpha+beta))) *
    (∑ j : Fin N,zeroIntegral (alpha+beta) (singleSource j (-beta/(alpha+beta)))
       (singleSource j (alpha/(alpha+beta)))) /
    ((N:ℝ)*(N.factorial:ℝ)*zeroPartition N (alpha+beta))

def analyticZeroLoop (N : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-u/2) * (∑ j : Fin N,(laguerre j).eval u) / N

theorem source_scale {N : ℕ} (j : Fin N) (d a : ℝ) :
    d • singleSource j a = singleSource j (d*a) := by
  funext i
  by_cases H:i=j <;> simp [singleSource,H,smul_eq_mul]

theorem zero_loop_exact {N : ℕ} (hN : 0<N) {alpha beta : ℝ} (ha : 0<alpha) (hb : 0<beta) :
    zeroWilson (N:=N) alpha beta =
      analyticZeroLoop N (2*alpha*beta/(alpha+beta)) := by
  have A : 0<alpha+beta := add_pos ha hb
  let d := heatScale (alpha+beta)
  let a := d*(-beta/(alpha+beta))
  let b := d*(alpha/(alpha+beta))
  have Q : -(a*b)=2*alpha*beta/(alpha+beta) := by
    unfold a b d
    rw [show -(heatScale (alpha+beta) * (-beta / (alpha+beta)) *
        (heatScale (alpha+beta) * (alpha/(alpha+beta)))) =
        heatScale (alpha+beta)^2*(alpha*beta/(alpha+beta)^2) by field_simp [A.ne'] <;> ring,heatScale_sq A]
    field_simp [A.ne']
  have F : (N.factorial:ℝ)≠0 := by positivity
  have G : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have P := (zeroPrefactor_pos N A).ne'
  have K := (partition_pos N).ne'
  unfold zeroWilson analyticZeroLoop
  simp_rw [zero_rescale A,source_scale,←Finset.mul_sum]
  change rexp _ * (zeroPrefactor N (alpha+beta) *
      ∑ j : Fin N,unitIntegral (singleSource j a) (singleSource j b)) / _ = _
  rw [unit_Laguerre,Q]
  unfold zeroPartition
  rw [zero_rescale A]
  simp only [smul_zero]
  rw [unit_eq_partition]
  have E : -(alpha*beta/(alpha+beta))=-(2*alpha*beta/(alpha+beta))/2 := by ring
  rw [E]
  field_simp [F,G,P,K] <;> ring

/-- In the full compact theory all integral Fourier vectors are retained. -/
theorem compact_partition_Poisson (N : ℕ) {A : ℝ} (H : 0<A) :
    compactPartition N A =
      (∑' k : Lattice N, dualCell H (0:cartan N) 0 (offset N) k) / (N.factorial:ℂ) := by
  rw [compactPartition,heat_Poisson H]

theorem compact_wilson_Poisson {N : ℕ} {alpha beta : ℝ} (ha : 0<alpha) (hb : 0<beta) :
    compactWilson (N:=N) alpha beta =
      Real.exp (-(alpha*beta/(alpha+beta))) *
      (∑ j : Fin N, ∑' k : Lattice N,
        dualCell (add_pos ha hb) (singleSource j (-beta/(alpha+beta)))
          (singleSource j (alpha/(alpha+beta))) (shiftedOffset alpha beta j) k) /
      ((N:ℂ)*(N.factorial:ℂ)*compactPartition N (alpha+beta)) := by
  rw [wilson_complete (add_pos ha hb).ne']
  simp_rw [heat_Poisson (add_pos ha hb)]

theorem zero_flux_identification {N : ℕ} {A : ℝ} (hA : 0<A) :
    dualCell hA (0:cartan N) 0 (offset N) 0 / (N.factorial:ℂ) =
      (zeroPartition N A:ℂ) := by
  rw [zero_cell_actual hA,zeroPartition,ofReal_div,ofReal_natCast]

/-- Analytic zero-sector readout, rather than continuation of the
full lattice. This is an exact equality to the independently
measured four-dimensional Wilson loop for real t. -/
theorem signed_zero_to_4d (N : ℕ) (t : ℝ) :
    analyticZeroLoop N (-(t^2)) = wilson N t := by
  rw [wilson_finite_laguerre,analyticZeroLoop]
  rw [neg_neg]

/-- Physical convention of arXiv:0804.4098 Eq.(4):
g²_2d=−g²_4d/(4πR²)=−g²_4d/totalArea, and α=g²_2d A₁/2, β=g²_2d A₂/2.
The analytically continued scalar is u=−g²_4d A₁ A₂/(totalArea)². -/
theorem area_dictionary (N : ℕ) {g A1 A2 : ℝ} (G : 0≤g) (H1 : 0<A1) (H2 : 0<A2) :
    let u := -(g*A1*A2/(A1+A2)^2)
    analyticZeroLoop N u = wilson N (sqrt (g*A1*A2/(A1+A2)^2)) := by
  dsimp only
  have T : 0≤g*A1*A2/(A1+A2)^2 := by positivity
  rw [←signed_zero_to_4d,Real.sq_sqrt T]

#print axioms zero_loop_exact
#print axioms compact_wilson_Poisson
#print axioms zero_flux_identification
#print axioms area_dictionary
end AdS5CFT4.Localization.SphereYMHeat
