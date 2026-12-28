import AdS5CFT4.Localization.DGWZeroDom
import AdS5CFT4.Localization.DGWZeroBorel
/-! # The full horizontal zero sector and its vertical Poisson partner
The theta equation is justified before summing the sign-changing B₂.
Only the same candidate observable is reindexed by inversion here. -/
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DGWZeroPoisson
open DGWLattice DGWRows DGWZeroDom DGWZeroKernel DGWZeroBorel

theorem plain_bounds {y : ℝ} (hy : 0<y) {n : ℤ} (hn : n≠0) :
    (∫t,‖plain y n t‖ ∂posm)≤(48*y^2/π^2)*(1/|(n:ℝ)|^4) := by
  have nc : (n:ℝ)≠0 := by exact_mod_cast hn
  let u := π/y*(n:ℝ)^2
  have U : 0<u := by dsimp [u];positivity
  calc
    _ ≤ ∫t,48*(t*exp (-u*t)) ∂posm := by
      apply integral_mono_ae (plain_i hy n).norm ((gamma_i U).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      unfold plain;rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact (mul_le_mul_of_nonneg_right (kernel_bound ht.out.le) (exp_pos _).le).trans_eq (by ring)
    _ = _ := by rw [integral_const_mul,igamma U,show |(n:ℝ)|^4=(n:ℝ)^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]];unfold u;field_simp [pi_ne_zero,hy.ne',nc] <;>ring

theorem direct_bounds {y : ℝ} (hy : 0<y) {n : ℤ} (hn : n≠0) :
    (∫t,‖direct y n t‖ ∂posm)≤(24*sqrt π/(π*y*sqrt (π*y)))*(1/|(n:ℝ)|^3) := by
  have nc : (n:ℝ)≠0 := by exact_mod_cast hn
  let u := π*y*(n:ℝ)^2
  have U : 0<u := by dsimp [u];positivity
  have I : Integrable (fun t : ℝ ↦sqrt t*exp (-u*t)) posm := by
    apply Integrable.of_integral_ne_zero;rw [gamma_half U];positivity
  calc
    _ ≤ ∫t,48*(sqrt t*exp (-u*t)) ∂posm := by
      apply integral_mono_ae (other_i hy n).2.norm (I.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;have T := ht.out
      have S := sqrt_pos.2 T
      unfold direct;rw [norm_mul,norm_div,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos S,abs_of_pos (exp_pos _)]
      have B : |B₂ t|/sqrt t≤48*sqrt t := by apply (div_le_iff₀ S).2;convert kernel_bound T.le using 1;rw [mul_assoc,←sq,sq_sqrt T.le]
      exact (mul_le_mul_of_nonneg_right B (exp_pos _).le).trans_eq (by ring)
    _ = _ := by
      rw [integral_const_mul,gamma_half U];unfold u;rw [sqrt_mul (mul_pos pi_pos hy).le,sqrt_sq_eq_abs]
      field_simp [pi_ne_zero,hy.ne',nc,(sqrt_pos.2 (mul_pos pi_pos hy)).ne',(abs_ne_zero.2 nc)]
      rw [show (n:ℝ)^2=|(n:ℝ)|^2 by simp];ring

theorem sums {y : ℝ} (hy : 0<y) :
    Summable (fun n : ℤ ↦∫t,‖plain y n t‖ ∂posm) ∧ Summable (fun n : ℤ ↦∫t,‖direct y n t‖ ∂posm) := by
  have split (F : ℤ→ℝ) (NN : ∀n,0≤F n) {a : ℕ} (A : 1<a) (c : ℝ)
      (H : ∀n:ℤ,n≠0→ F n≤c*(1/|(n:ℝ)|^a)) : Summable F := by
    apply (((hasSum_ite_eq (0:ℤ) (F 0)).summable).add ((IIBR4Constant.int_spectrum a A).mul_left c)).of_nonneg_of_le NN
    intro i;by_cases h : i=0
    · subst i;have az : a≠0 := by omega
      simp [az]
    · simpa [h] using H i h
  exact ⟨split _ (fun _ ↦integral_nonneg (fun _ ↦norm_nonneg _)) (by decide : 1<4) _ (fun _ h ↦plain_bounds hy h),
    split _ (fun _ ↦integral_nonneg (fun _ ↦norm_nonneg _)) (by decide : 1<3) _ (fun _ h ↦direct_bounds hy h)⟩

theorem pointwise {y t : ℝ} (hy : 0<y) (ht : 0<t) :
    (∑' n : ℤ,plain y n t)=sqrt y*∑' n : ℤ,dual y n t := by
  have P := Real.tsum_exp_neg_mul_int_sq (div_pos ht hy)
  have F (n : ℤ) : plain y n t=B₂ t*exp (-π*(t/y)*(n:ℝ)^2) := by unfold plain;congr 2;ring
  have D (n : ℤ) : dual y n t=B₂ t/sqrt t*exp (-π/(t/y)*(n:ℝ)^2) := by unfold dual;congr 2;field_simp [ht.ne',hy.ne'] <;>ring
  simp_rw [F,D];rw [tsum_mul_left,tsum_mul_left,P,←sqrt_eq_rpow,sqrt_div ht.le,one_div_div];ring

theorem V_sum {y : ℝ} (hy : 0<y) : Summable (fun n : ℤ ↦V (π*y*(n:ℝ)^2)) := by
  have G := (sums hy).2.of_norm_bounded (f:=fun n : ℤ ↦∫t,direct y n t ∂posm) (fun n ↦norm_integral_le_integral_norm _)
  exact G

theorem horizontal {y : ℝ} (hy : 0<y) :
    1/2+periodize y 0 0=sqrt y*∑'n : ℤ,V (π*y*(n:ℝ)^2) := by
  have ⟨P,V⟩ := sums hy
  have Q : Summable (fun n : ℤ ↦∫t,‖dual y n t‖ ∂posm) := by simpa only [same_norm hy] using V
  have F (n : ℤ) : (∫t,plain y n t ∂posm)=(if n=0 then 1/2 else 0)+cell (π/y*(n:ℝ)^2) := by
    by_cases h : n=0
    · subst n;simp [plain,cell,DGWZeroKernel.half_mass,posm]
    · have k : (n:ℝ)≠0 := by exact_mod_cast h
      simp [h,cell,(by positivity : 0<π/y*(n:ℝ)^2).ne',plain,posm]
  have A : Summable (fun n : ℤ ↦cell (π/y*(n:ℝ)^2)) := by
    have G := (P.of_norm_bounded (f:=fun n : ℤ ↦∫t,plain y n t ∂posm) (fun _ ↦norm_integral_le_integral_norm _)).sub (hasSum_ite_eq (0:ℤ) (1/2:ℝ)).summable
    exact G.congr (fun i ↦by rw [F];abel)
  have L : (∑'n : ℤ,∫t,plain y n t ∂posm)=1/2+periodize y 0 0 := by
    simp_rw [F];rw [Summable.tsum_add (hasSum_ite_eq _ _).summable A,tsum_ite_eq];simp [periodize,w]
  rw [←L,integral_tsum_of_summable_integral_norm (plain_i hy) P]
  calc
    _ = ∫t,sqrt y*∑'n : ℤ,dual y n t ∂posm := setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦pointwise hy ht)
    _ = _ := by rw [integral_const_mul,←integral_tsum_of_summable_integral_norm (fun n ↦(other_i hy n).1) Q];simp_rw [same hy];rfl

#print axioms horizontal
end AdS5CFT4.Localization.DGWZeroPoisson
