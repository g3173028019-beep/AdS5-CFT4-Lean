import AdS5CFT4.Localization.RankThetaRows
/-! # Absolute signed half-line Poisson control at arbitrary finite rank
The precise original reciprocal relation now follows independently for the
Jacobi kernel, and the true half-weighted L¹ integral transfers from the
measured Hermite gap. Every zero or nonzero harmonic is treated before
the actual signed Poisson exchange.
-/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.RankTheta
open DGWRankLattice DGWRankPolynomial
abbrev posm : Measure ℝ:=volume.restrict (Ioi 0)

def plain(n:ℕ)(y:ℝ)(d:ℤ)(t:ℝ):ℝ:=B n t*exp (-(π/y*(d:ℝ)^2)*t)
def direct(n:ℕ)(y:ℝ)(d:ℤ)(t:ℝ):ℝ:=B n t/sqrt t*exp (-(π*y*(d:ℝ)^2)*t)
def dual(n:ℕ)(y:ℝ)(d:ℤ)(t:ℝ):ℝ:=B n t/sqrt t*exp (-(π*y*(d:ℝ)^2)/t)

theorem half_i{n:ℕ}(N:2≤n):Integrable (fun t:ℝ↦B n t/sqrt t) posm:=by
  obtain ⟨m,rfl⟩:∃m:ℕ,n=m+2:=⟨n-2,by omega⟩
  apply (GapBorel.half_integrable m).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  rw [GapRank.all_rank_Jacobi m T.out]

theorem b_inversion{n:ℕ}(N:2≤n){t:ℝ}(T:0<t):B n (1/t)=t*B n t:=by
  have H:=DGWRankInversion.inversion N T
  field_simp [T.ne'] at H ⊢
  linarith

theorem reverse_integral(b f:ℝ→ℝ)(inv:∀t>0,b (1/t)=t*b t):
    (∫t in Ioi (0:ℝ),b t/sqrt t*f (1/t))=∫t in Ioi (0:ℝ),b t/sqrt t*f t:=by
  rw [←integral_comp_rpow_Ioi (fun t:ℝ↦b t/sqrt t*f t) (p:=(-1:ℝ)) (by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t T0
  have T:=T0.out
  have S:=sqrt_pos.2 T
  norm_num [smul_eq_mul,Real.rpow_neg_one,←one_div]
  rw [inv _ T]
  field_simp [T.ne',S.ne']
  rw [sq_sqrt T.le] <;>ring

theorem plain_i{n:ℕ}(N:2≤n){y:ℝ}(Y:0<y)(d:ℤ):Integrable (plain n y d) posm:=by
  by_cases H:d=0
  · subst d
    rw [show plain n y 0=B n by funext t;simp [plain]]
    exact B_integrable N
  · have D:(d:ℝ)≠0:=by exact_mod_cast H
    exact rank_integrable N (by positivity:0<π/y*(d:ℝ)^2)

theorem other_i{n:ℕ}(N:2≤n){y:ℝ}(Y:0<y)(d:ℤ):
    Integrable (dual n y d) posm∧Integrable (direct n y d) posm:=by
  have helper(f:ℝ→ℝ)(M:Measurable f)(P:∀t>0,0≤f t):
      Integrable (fun t:ℝ↦B n t/sqrt t*exp (-f t)) posm:=by
    apply (half_i N).norm.mono' (by apply Measurable.aestronglyMeasurable;unfold DGWRankPolynomial.B;fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    rw [norm_mul,Real.norm_eq_abs (exp _),abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.2 (neg_nonpos.mpr (P t T.out)))
  constructor
  · apply (helper (fun t↦π*y*(d:ℝ)^2/t) (by fun_prop) (by intro t T;positivity)).congr
    filter_upwards with t
    unfold dual
    rw [neg_div]
  · apply (helper (fun t↦π*y*(d:ℝ)^2*t) (by fun_prop) (by intro t T;positivity)).congr
    filter_upwards with t
    unfold direct
    rw [neg_mul]

theorem same{n:ℕ}(N:2≤n)(y:ℝ)(d:ℤ):
    (∫t,dual n y d t ∂posm)=∫t,direct n y d t ∂posm:=by
  have R:=reverse_integral (B n) (fun t:ℝ↦exp (-(π*y*(d:ℝ)^2)*t)) (fun _ T↦b_inversion N T)
  simpa only [dual,direct,mul_one_div] using R

theorem same_norm{n:ℕ}(N:2≤n)(y:ℝ)(d:ℤ):
    (∫t,‖dual n y d t‖ ∂posm)=∫t,‖direct n y d t‖ ∂posm:=by
  have I(t:ℝ)(T:0<t):|B n (1/t)|=t*|B n t|:=by rw [b_inversion N T,abs_mul,abs_of_pos T]
  have R:=reverse_integral (fun t↦|B n t|) (fun t:ℝ↦exp (-(π*y*(d:ℝ)^2)*t)) I
  simpa only [dual,direct,norm_mul,norm_div,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),abs_of_pos (exp_pos _),mul_one_div] using R

theorem gamma_half{u:ℝ}(H:0<u):(∫t in Ioi (0:ℝ),sqrt t*exp (-u*t))=sqrt π/(2*u*sqrt u):=by
  have G:=integral_rpow_mul_exp_neg_mul_Ioi (a:=(3/2:ℝ)) (by norm_num) H
  have A:Gamma (3/2)=sqrt π/2:=by rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq];ring
  rw [show (3/2:ℝ)-1=1/2 by norm_num,A,show (3/2:ℝ)=1/2+1 by norm_num,rpow_add (by positivity),rpow_one] at G
  simp_rw [←sqrt_eq_rpow] at G
  rw [sqrt_div zero_le_one,sqrt_one] at G
  convert G using 1 <;>first | (apply setIntegral_congr_fun measurableSet_Ioi;intro t _;rw [neg_mul]) | ring

theorem plain_bounds{n:ℕ}(N:2≤n){y:ℝ}(Y:0<y){d:ℤ}(D:d≠0):
    (∫t,‖plain n y d t‖ ∂posm)≤(coefficientMass n*y^2/π^2)*(1/|(d:ℝ)|^4):=by
  have E:(d:ℝ)≠0:=by exact_mod_cast D
  let u:=π/y*(d:ℝ)^2
  have U:0<u:=by unfold u;positivity
  calc
    _≤∫t,coefficientMass n*(t*exp (-u*t)) ∂posm:=by
      apply integral_mono_ae (plain_i N Y d).norm ((DGWLattice.gamma_i U).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      unfold plain
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact (mul_le_mul_of_nonneg_right (B_linear N T.out.le) (exp_pos _).le).trans_eq (by ring)
    _=_:=by
      rw [integral_const_mul,DGWLattice.igamma U,show |(d:ℝ)|^4=(d:ℝ)^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]]
      unfold u
      field_simp [Y.ne',pi_ne_zero,E] <;>ring

theorem direct_bounds{n:ℕ}(N:2≤n){y:ℝ}(Y:0<y){d:ℤ}(D:d≠0):
    (∫t,‖direct n y d t‖ ∂posm)≤(coefficientMass n/2*sqrt π/(π*y*sqrt (π*y)))*(1/|(d:ℝ)|^3):=by
  have E:(d:ℝ)≠0:=by exact_mod_cast D
  let u:=π*y*(d:ℝ)^2
  have U:0<u:=by unfold u;positivity
  have I:Integrable (fun t:ℝ↦sqrt t*exp (-u*t)) posm:=by
    apply Integrable.of_integral_ne_zero
    rw [gamma_half U]
    positivity
  calc
    _≤∫t,coefficientMass n*(sqrt t*exp (-u*t)) ∂posm:=by
      apply integral_mono_ae (other_i N Y d).2.norm (I.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have T:=ht.out
      have S:=sqrt_pos.2 T
      unfold direct
      rw [norm_mul,norm_div,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos S,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      have B0:|B n t|/sqrt t≤coefficientMass n*sqrt t:=by
        apply (div_le_iff₀ S).2
        convert B_linear N T.le using 1
        rw [mul_assoc,←sq,sq_sqrt T.le]
      exact (mul_le_mul_of_nonneg_right B0 (exp_pos _).le).trans_eq (by ring)
    _=_:=by
      rw [integral_const_mul,gamma_half U]
      unfold u
      rw [sqrt_mul (mul_pos pi_pos Y).le,sqrt_sq_eq_abs]
      field_simp [pi_ne_zero,Y.ne',E,(sqrt_pos.2 (mul_pos pi_pos Y)).ne',(abs_ne_zero.2 E)]
      rw [show (d:ℝ)^2=|(d:ℝ)|^2 by simp] <;>ring

theorem norm_sums{n:ℕ}(N:2≤n){y:ℝ}(Y:0<y):
    Summable (fun d:ℤ↦∫t,‖plain n y d t‖ ∂posm) ∧
      Summable (fun d:ℤ↦∫t,‖direct n y d t‖ ∂posm):=by
  have split(F:ℤ→ℝ)(NN:∀d,0≤F d){k:ℕ}(K:1<k)(C:ℝ)
      (D:∀d:ℤ,d≠0→F d≤C*(1/|(d:ℝ)|^k)):Summable F:=by
    apply (((hasSum_ite_eq (0:ℤ) (F 0)).summable).add ((IIBR4Constant.int_spectrum k K).mul_left C)).of_nonneg_of_le NN
    intro d
    by_cases H:d=0
    · subst d
      have K0:k≠0:=by omega
      simp [K0]
    · simpa [H] using D d H
  exact ⟨split _ (fun _↦integral_nonneg (fun _↦norm_nonneg _)) (by decide:1<4) _ (fun _ H↦plain_bounds N Y H),
    split _ (fun _↦integral_nonneg (fun _↦norm_nonneg _)) (by decide:1<3) _ (fun _ H↦direct_bounds N Y H)⟩

#print axioms same_norm
#print axioms norm_sums
end AdS5CFT4.Localization.RankTheta
