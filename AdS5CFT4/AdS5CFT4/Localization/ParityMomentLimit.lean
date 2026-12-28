import AdS5CFT4.Localization.SelectedOrbitalMoments
import AdS5CFT4.Localization.SelectedHermiteKernel
import AdS5CFT4.Localization.JointHermiteOneMoment
import AdS5CFT4.Localization.OrientifoldWilson
import Mathlib.Data.Nat.Choose.Bounds
/-! Actual all-degree planar B/C/D single-color moments. The even
and odd half-seas have exactly the same limiting radius-two law
as the full 2N occupied oscillator sea at the scale 1/√(2N).
We compare actual adjacent-level moments by monotonicity and a
finite telescoping upper bound; no parity-adjusted planar density
or Riemann-sum ansatz is imposed. -/
open MeasureTheory ProbabilityTheory Finset Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SelectedJoint
open JointHermite OrientifoldWilson
def scale2(N:ℕ):ℝ:=scale (2*N)
def coeffTotal(d:ℕ):ℝ:=∑j∈range (d/2+1),momentCoeff d j
lemma scale2_nonneg(N:ℕ):0≤scale2 N:=by unfold scale2 scale;positivity
lemma scale2_le_one{N:ℕ}(H:0<N):scale2 N≤1:=by
  have E:1≤sqrt (↑(2*N):ℝ):=by apply (le_sqrt (by norm_num) (Nat.cast_nonneg _)).2;norm_num;exact_mod_cast (show 1≤2*N by omega)
  exact inv_le_one_of_one_le₀ E
lemma scale2_sq{N:ℕ}(H:0<N):(scale2 N)^2*(2*N:ℕ)=1:=by
  have N0:(↑(2*N):ℝ)≠0:=by exact_mod_cast (show 2*N≠0 by omega)
  unfold scale2 scale
  rw [inv_pow,sq_sqrt (Nat.cast_nonneg _),inv_mul_cancel₀ N0]
lemma scaled_orb_bound{N m:ℕ}(H:0<N)(M:m≤2*N)(d:ℕ):
    (scale2 N)^d*orbitalMoment m d≤coeffTotal d:=by
  rw [orbital_moment_formula,mul_sum]
  unfold coeffTotal
  apply sum_le_sum
  intro j J
  have D:2*j≤d:=by have :=mem_range.mp J;omega
  have P:(m.choose j:ℝ)≤(↑(2*N):ℝ)^j:=by
    exact_mod_cast (Nat.choose_le_pow m j).trans (Nat.pow_le_pow_left M _)
  have Q:(scale2 N)^d≤(scale2 N)^(2*j):=by
    rw [show d=2*j+(d-2*j) by omega,pow_add]
    exact mul_le_of_le_one_right (pow_nonneg (scale2_nonneg _) _) (pow_le_one₀ (scale2_nonneg _) (scale2_le_one H))
  have B:(scale2 N)^d*(m.choose j:ℝ)≤1:=by
    calc
      _≤(scale2 N)^(2*j)*(↑(2*N):ℝ)^j:=mul_le_mul Q P (by positivity) (pow_nonneg (scale2_nonneg _) _)
      _=1:=by rw [pow_mul,←mul_pow,scale2_sq H,one_pow]
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right B (momentCoeff_nonneg d j)).trans_eq (one_mul _)
lemma sum_evenodd(N:ℕ)(f:ℕ→ℝ):
    (∑i∈range (2*N),f i)=∑j∈range N,(f (2*j)+f (2*j+1)):=by
  induction N with
  | zero=>simp
  | succ N IH=>
    rw [show 2*(N+1)=2*N+1+1 by omega,sum_range_succ,sum_range_succ,IH,sum_range_succ]
    ring
lemma telescoping_pairs(N d:ℕ):
    (∑i∈range N,(orbitalMoment (2*i+1) d-orbitalMoment (2*i) d))≤
      orbitalMoment (2*N) d-orbitalMoment 0 d:=by
  induction N with
  | zero=>simp
  | succ N IH=>
    rw [sum_range_succ]
    have H:=orbital_moment_monotone d (show 2*N+1≤2*(N+1) by omega)
    linarith
def parityMoment(N e d:ℕ):ℝ:=
    (scale2 N)^d*(∑j∈range N,orbitalMoment (2*j+e) d)/(N:ℝ)
lemma parity_measure(N e d:ℕ):
    (∫x:ℝ,(scale2 N*x)^d*SelectedJoint.kernel (chosen e N) x x ∂stdGaussian)/(N:ℝ)=parityMoment N e d:=by
  unfold parityMoment SelectedJoint.kernel
  simp_rw [term_diag,mul_sum]
  rw [integral_finsetSum _ (fun i _↦by
    have H:=JointHermite.weighted_orbital_integrable (idx (chosen e N) i) (idx (chosen e N) i) d
    simpa [orb,mul_pow,mul_assoc] using H.const_mul ((scale2 N)^d))]
  simp_rw [mul_pow,mul_assoc,integral_const_mul,orb_read]
  have F(i:Fin N):(∫x:ℝ,x^d*((hermiteR (chosen e N i)).eval x*(hermiteR (chosen e N i)).eval x/
      (chosen e N i).factorial) ∂stdGaussian)=orbitalMoment (2*i.val+e) d:=by
    unfold orbitalMoment chosen OrientifoldHermiteParity.occupation
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x↦by ring)
  simp_rw [F,←mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ↦orbitalMoment (2*i+e) d) N]
lemma full_diag_mom(N d:ℕ):
    diagMoment (2*N) d=(scale2 N)^d*(∑i∈range (2*N),orbitalMoment i d)/(↑(2*N):ℝ):=by
  unfold diagMoment scale2
  simp_rw [HermiteKernel.kernel_fin,mul_sum]
  rw [integral_finsetSum _ (fun i _↦by
    have H:=JointHermite.weighted_orbital_integrable i i d
    simpa [JointHermite.orbitalPair, HermiteKernel.basisTerm, mul_pow,mul_assoc] using H.const_mul ((scale (2*N))^d))]
  simp_rw [mul_pow,mul_assoc,integral_const_mul]
  have F(i:Fin (2*N)):(∫x:ℝ,x^d*(WilsonMultiplicative.hfun i x*WilsonMultiplicative.hfun i x/(i.val.factorial:ℝ)) ∂stdGaussian)=orbitalMoment i.val d:=by
    unfold orbitalMoment WilsonMultiplicative.hfun
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x↦by ring)
  simp_rw [F,←mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ↦orbitalMoment i d) (2*N)]
lemma average_parity{N:ℕ}(H:0<N)(d:ℕ):
    (parityMoment N 0 d+parityMoment N 1 d)/2=diagMoment (2*N) d:=by
  rw [full_diag_mom,sum_evenodd,sum_add_distrib]
  unfold parityMoment
  simp only [add_zero,Nat.cast_mul,Nat.cast_ofNat]
  ring
lemma parity_difference{N:ℕ}(H:0<N)(d:ℕ):
    0≤parityMoment N 1 d-parityMoment N 0 d ∧
    parityMoment N 1 d-parityMoment N 0 d≤coeffTotal d/(N:ℝ):=by
  have P:(0:ℝ)<N:=by exact_mod_cast H
  have E:parityMoment N 1 d-parityMoment N 0 d=
    (scale2 N)^d*(∑i∈range N,(orbitalMoment (2*i+1) d-orbitalMoment (2*i) d))/(N:ℝ):=by
    unfold parityMoment
    simp only [add_zero,sum_sub_distrib]
    ring
  rw [E]
  have A:0≤(scale2 N)^d:=by unfold scale2 scale;positivity
  constructor
  · apply div_nonneg _ P.le
    apply mul_nonneg A
    exact sum_nonneg (fun i _↦sub_nonneg.mpr (orbital_moment_monotone d (by omega)))
  · apply div_le_div_of_nonneg_right _ P.le
    calc
      _≤(scale2 N)^d*(orbitalMoment (2*N) d-orbitalMoment 0 d):=mul_le_mul_of_nonneg_left (telescoping_pairs N d) A
      _≤(scale2 N)^d*orbitalMoment (2*N) d:=by gcongr;exact sub_le_self _ (orbital_moment_nonneg _ _)
      _≤coeffTotal d:=scaled_orb_bound H le_rfl d
lemma parity_close{N e:ℕ}(H:0<N)(E:e≤1)(d:ℕ):
    |parityMoment N e d-diagMoment (2*N) d|≤coeffTotal d/(N:ℝ):=by
  rw [←average_parity H]
  have D:=parity_difference H d
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp E with rfl|rfl <;>apply abs_le.mpr <;>constructor <;>linarith [D.1,D.2]
theorem parity_moment_limit(e d:ℕ)(E:e≤1):
    Tendsto (fun n:ℕ↦parityMoment (n+2) e d) atTop (𝓝 (semicircle (fun x↦x^d))) :=by
  have T:Tendsto (fun n:ℕ↦2*n+2) atTop atTop:=
    tendsto_atTop_mono (fun n↦show n≤2*n+2 by omega) tendsto_id
  have H: Tendsto (fun n:ℕ↦diagMoment (2*(n+2)) d) atTop (𝓝 (semicircle (fun x↦x^d))) :=by
    simpa [Function.comp_def,show ∀n:ℕ,2*n+2+2=2*(n+2) by omega] using (diagMoment_limit d).comp T
  have L:Tendsto (fun n:ℕ↦coeffTotal d/(n+2:ℝ)) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)).const_mul (coeffTotal d)
  have B:Tendsto (fun n:ℕ↦parityMoment (n+2) e d-diagMoment (2*(n+2)) d) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L.neg L
    · filter_upwards with n
      simpa only [Nat.cast_add,Nat.cast_ofNat] using (abs_le.mp (parity_close (by omega:n+2>0) E d)).1
    · filter_upwards with n
      simpa only [Nat.cast_add,Nat.cast_ofNat] using (abs_le.mp (parity_close (by omega:n+2>0) E d)).2
  simpa only [sub_add_cancel,zero_add] using B.add H
#print axioms parity_moment_limit
end AdS5CFT4.Localization.SelectedJoint
