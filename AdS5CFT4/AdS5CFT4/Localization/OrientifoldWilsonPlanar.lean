import AdS5CFT4.Localization.OrientifoldWilsonCrosscap
import AdS5CFT4.Localization.HermiteKernel
/-! # Actual 't Hooft limit and first SO/Sp parity difference
At rank n use the common matrix source g=u/(2n), u=λ/4,
matching the existing U(2n) planar normalization. An actual
interval bound on the integrated difference shows O(1/n)
and both orientifold loops have the same planar Bessel readout.
The normalization here fixes matrix variance times 2n, not the
O3-shifted N5 convention; these are not conflated.
-/
noncomputable section
open Real Filter Set Finset MeasureTheory
open scoped Topology Interval
namespace AdS5CFT4.Localization.OrientifoldWilsonPlanar
open OrientifoldWilson OrientifoldWilsonCrosscap

theorem unitary_positive{n:ℕ}(N:0<n){g:ℝ}(G:0 ≤ g):0 ≤ unitaryLoop n g:=by
  unfold unitaryLoop orb lagPos
  simp_rw [laguerre_negative]
  positivity
theorem uniform_bound{n:ℕ}(N:0<n){u:ℝ}(U:0 ≤ u):
    unitaryLoop n (u/n) ≤ exp (3*u/2):=by
  have N0:0<(n:ℝ):=by exact_mod_cast N
  unfold unitaryLoop
  apply (div_le_iff₀ N0).2
  calc
    _ ≤ ∑j∈range n,exp (3*u/2) := by
      apply sum_le_sum
      intro j J
      have X:0 ≤ u/n:=by positivity
      rw [orbit_formula j X]
      have H:=HermiteKernel.orbital_upper j (sqrt (u/n))
      rw [sq_sqrt X,←exp_add] at H
      apply H.trans (exp_le_exp.mpr _)
      have K:(j:ℝ) ≤ n:=by exact_mod_cast (mem_range.mp J).le
      have N1:(1:ℝ) ≤ n:=by exact_mod_cast (show 1≤n by omega)
      have Q:u/n ≤ u:=(div_le_iff₀ N0).2 (by nlinarith [mul_nonneg U (sub_nonneg.mpr N1)])
      have M:(j:ℝ)*(u/n) ≤ u:=by
        apply (mul_le_mul_of_nonneg_right K X).trans
        rw [show (n:ℝ)*(u/n)=u by field_simp [N0.ne'] ]
      linarith only [Q,M]
    _ = _ := by simp;ring

def scaledU(n:ℕ)(v:ℝ):ℝ:=unitaryLoop (2*n) (v/(2*n))
theorem limit_scaledU(u:ℝ)(U:0 ≤ u):Tendsto (fun n:ℕ↦scaledU n u) atTop (𝓝 (besselRatio u)):=by
  have H:Tendsto (fun n:ℕ↦2*n) atTop atTop:=by
    apply tendsto_atTop.2;intro k
    filter_upwards [eventually_ge_atTop k] with n N
    omega
  have D:=(wilson_planar_limit u U).comp H
  convert D using 1
  funext n
  unfold scaledU
  have E:0 ≤ u/(2*n:ℝ):=by positivity
  simpa using (U_measured (2*n) E).symm

theorem parity_difference_bound{n:ℕ}(N:0<n){u:ℝ}(U:0 ≤ u):
    0 ≤ symplectic n (sqrt (u/(2*n)))-evenSO n (sqrt (u/(2*n))) ∧
    symplectic n (sqrt (u/(2*n)))-evenSO n (sqrt (u/(2*n))) ≤
      (u/(2*n))*exp (3*u/2):=by
  have N2:0<(2*n:ℕ):=by omega
  have X:0 ≤ u/(2*n:ℝ):=by positivity
  rw [Sp_measured N X,SO_measured N X,genuine_crosscap_integral N]
  have H:Continuous (unitaryLoop (2*n)):=by unfold unitaryLoop orb lagPos;fun_prop
  constructor
  · exact intervalIntegral.integral_nonneg X (fun v V↦unitary_positive N2 V.1)
  · have B(v:ℝ)(V:v∈Icc 0 (u/(2*n:ℝ))):unitaryLoop (2*n) v ≤ exp (3*u/2):=by
      let s:ℝ:=v*(2*n)
      have S:0 ≤ s:=mul_nonneg V.1 (by positivity)
      have K:s ≤ u:=by
        dsimp [s]
        exact (mul_le_mul_of_nonneg_right V.2 (by positivity)).trans_eq (by field_simp)
      have T:=uniform_bound N2 S
      push_cast at T
      have G:(2*n:ℝ)≠0:=by positivity
      have E:s/(2*n)=v:=by dsimp [s];field_simp
      rw [E] at T
      exact T.trans (exp_le_exp.mpr (by linarith))
    have D:=intervalIntegral.integral_mono_on (μ:=volume) X (H.intervalIntegrable _ _)
      (intervalIntegrable_const (c:=exp (3*u/2))) B
    simpa [sub_zero, mul_comm] using D

theorem actual_planar_common(u:ℝ)(U:0 ≤ u):
    Tendsto (fun n:ℕ↦evenSO n (sqrt (u/(2*n)))) atTop (𝓝 (besselRatio u)) ∧
    Tendsto (fun n:ℕ↦symplectic n (sqrt (u/(2*n)))) atTop (𝓝 (besselRatio u)):=by
  have H:=limit_scaledU u U
  have C:Tendsto (fun n:ℕ↦u/(2*n:ℝ)*exp (3*u/2)) atTop (𝓝 0):=by
    have T:=(tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (u/2*exp (3*u/2))
    rw [mul_zero] at T
    apply T.congr
    intro n
    ring
  have Z:Tendsto (fun n:ℕ↦symplectic n (sqrt (u/(2*n)))-evenSO n (sqrt (u/(2*n)))) atTop (𝓝 0):=by
    apply squeeze_zero' _ _ C
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
      exact (parity_difference_bound N U).1
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
      exact (parity_difference_bound N U).2
  have Z2:=Z.div_const 2
  rw [zero_div] at Z2
  have V:Tendsto (fun n:ℕ↦(evenSO n (sqrt (u/(2*n)))+symplectic n (sqrt (u/(2*n))))/2)
      atTop (𝓝 (besselRatio u)):=by
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
    have X:0 ≤ u/(2*n:ℝ):=by positivity
    unfold scaledU
    rw [Sp_measured N X,SO_measured N X,true_sum N]
    ring
  constructor
  · have W:=V.sub Z2
    rw [sub_zero] at W
    exact W.congr (fun n↦by ring)
  · have W:=V.add Z2
    rw [add_zero] at W
    exact W.congr (fun n↦by ring)
#print axioms parity_difference_bound
#print axioms actual_planar_common
end AdS5CFT4.Localization.OrientifoldWilsonPlanar
