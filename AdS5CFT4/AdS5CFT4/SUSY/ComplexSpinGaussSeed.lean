import AdS5CFT4.SUSY.ComplexSpinGaussBound
import AdS5CFT4.SUSY.LightconeRealGaussEdge
import AdS5CFT4.SUSY.LightconeRealSeedRatio
/-! The actual complex collinear inversion seed at positive real cross
ratio: convergent Gauss series, uniform logarithmic endpoint bound,
holomorphic exchanged half-weight. In particular k_2(z)=-log(1-z). -/
noncomputable section
namespace AdS5CFT4.SUSY.ComplexSpin
open Real Complex Set Filter Blocks MarginalSpin PositiveLightcone
open scoped Topology ENNReal

def complexCell(h:ℂ)(z:ℝ)(n:ℕ):ℂ:=(z:ℂ)^h*complexCoeff h n*(z:ℂ)^n

lemma actual_complex_cpow_bound(h:ℂ)(H:0<h.re)(z:ℝ)(Z:z∈UnitOpen):
    ‖(z:ℂ)^h‖≤1:=by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Z.1.ne'),Complex.norm_exp,←Complex.ofReal_log Z.1.le]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos Z.1.le Z.2.le) H.le

lemma actual_complex_cell_bound(h:ℂ)(H:0<h.re)(M:ℝ)(M1:1≤M)(B:‖h‖≤M)(z:ℝ)(Z:z∈UnitOpen)(n:ℕ):
    ‖complexCell h z n‖≤complexLogBound M*(z^n/((n:ℝ)+1)):=by
  unfold complexCell
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Z.1]
  calc
    _≤(1*(complexLogBound M/((n:ℝ)+1)))*z^n:=mul_le_mul_of_nonneg_right
      (mul_le_mul (actual_complex_cpow_bound h H z Z) (actual_complex_coeff_bound h H M M1 B n)
        (norm_nonneg _) (by norm_num)) (pow_nonneg Z.1.le _)
    _=_:=by ring

theorem actual_complex_seed_sum(h:ℂ)(H:0<h.re)(z:ℝ)(Z:z∈UnitOpen):
    HasSum (complexCell h z) (seed 0 0 h (z:ℂ)):=by
  have N:‖(z:ℂ)‖ₑ<1:=by
    apply ENNReal.coe_lt_coe.mpr
    change ‖(z:ℂ)‖<1
    simpa [Complex.norm_real,abs_of_pos Z.1] using Z.2
  have E:‖(z:ℂ)‖ₑ<(gauss h h (2*h)).radius:=N.trans_le (gauss_radius h h (2*h) (complex_regular h H))
  have P:HasSum (fun n:ℕ=>(z:ℂ)^n*(gauss h h (2*h)).coeff n) ((gauss h h (2*h)).sum z):=powers _ E
  unfold seed
  simp only [add_zero]
  refine (P.mul_left ((z:ℂ)^h)).congr ?_
  intro n
  unfold complexCell complexCoeff
  ring

theorem actual_complex_seed_log_bound(h:ℂ)(H:0<h.re)(M:ℝ)(M1:1≤M)(B:‖h‖≤M)(z:ℝ)(Z:z∈UnitOpen):
    ‖seed 0 0 h (z:ℂ)‖≤complexLogBound M*((-Real.log (1-z))/z):=by
  have E:HasSum (fun n:ℕ=>complexLogBound M*(z^n/((n:ℝ)+1))) (complexLogBound M*((-Real.log (1-z))/z)):=
    (actual_harmonic_series Z).mul_left _
  have P:=actual_complex_seed_sum h H z Z
  have S:Summable (fun n=>‖complexCell h z n‖):=
    E.summable.of_nonneg_of_le (fun _=>norm_nonneg _) (actual_complex_cell_bound h H M M1 B z Z)
  rw [←P.tsum_eq,←E.tsum_eq]
  exact (norm_tsum_le_tsum_norm S).trans
    (S.tsum_le_tsum (actual_complex_cell_bound h H M M1 B z Z) E.summable)

lemma actual_complex_cell_holomorphic(z:ℝ)(Z:z∈UnitOpen)(n:ℕ):
    DifferentiableOn ℂ (fun h=>complexCell h z n) complexHalfPlane:=by
  have N:(z:ℂ)≠0:=by exact_mod_cast Z.1.ne'
  have P:Differentiable ℂ (fun h:ℂ=>(z:ℂ)^h):=by
    simp_rw [Complex.cpow_def_of_ne_zero N]
    fun_prop
  exact (P.differentiableOn.mul (actual_complex_coeff_holomorphic n)).mul_const _

theorem actual_complex_seed_holomorphic(z:ℝ)(Z:z∈UnitOpen):
    DifferentiableOn ℂ (fun h=>seed 0 0 h (z:ℂ)) complexHalfPlane:=by
  intro h H
  let M:=‖h‖+1
  let U:=complexHalfPlane∩Metric.ball 0 M
  have O:IsOpen U:=actual_halfPlane_open.inter Metric.isOpen_ball
  have T:h∈U:=⟨H,by dsimp [M];rw [Metric.mem_ball,dist_zero_right];linarith⟩
  have M1:1≤M:=by dsimp [M];linarith [norm_nonneg h]
  have S:=((actual_harmonic_series Z).mul_left (complexLogBound M)).summable
  have D:=Complex.differentiableOn_tsum_of_summable_norm S
    (fun n=>(actual_complex_cell_holomorphic z Z n).mono (inter_subset_left (t:=Metric.ball 0 M))) O
    (fun n h hh=>actual_complex_cell_bound h hh.1 M M1 (by
      have E:=hh.2
      rw [Metric.mem_ball,dist_zero_right] at E
      exact E.le) z Z n)
  have E:DifferentiableOn ℂ (fun h=>seed 0 0 h (z:ℂ)) U:=
    D.congr (fun h hh=>(actual_complex_seed_sum h hh.1 z Z).tsum_eq.symm)
  exact (E.differentiableAt (O.mem_nhds T)).differentiableWithinAt

lemma actual_complex_unit_coeff(n:ℕ):complexCoeff 1 n=1/((n:ℂ)+1):=by
  induction n with
  | zero=>simp [actual_complex_coeff_zero]
  | succ n ih=>
    rw [actual_complex_coeff_step 1 (by norm_num) n,ih]
    unfold complexStep
    push_cast
    have N:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
    have N2:(n:ℂ)+1+1≠0:=by exact_mod_cast Nat.succ_ne_zero (n+1)
    have N3:(2:ℂ)+(n:ℂ)≠0:=by convert N2 using 1 <;> ring
    field_simp [N,N2,N3] <;> ring

theorem actual_lc_unit_seed(z:ℝ)(Z:z∈UnitOpen):lcRealSeed 1 z=-Real.log (1-z):=by
  have E:=actual_complex_seed_sum 1 (by norm_num) z Z
  rw [←Complex.ofReal_one,←actual_lc_seed 1 z (by norm_num) Z] at E
  have V:HasSum (fun n:ℕ=>((z*(z^n/((n:ℝ)+1)):ℝ):ℂ)) ((z*((-Real.log (1-z))/z):ℝ):ℂ):=
    Complex.ofRealCLM.hasSum ((actual_harmonic_series Z).mul_left z)
  have Q:complexCell 1 z=(fun n:ℕ=>((z*(z^n/((n:ℝ)+1)):ℝ):ℂ)):=by
    funext n
    unfold complexCell
    rw [actual_complex_unit_coeff,Complex.cpow_one]
    push_cast
    ring
  change HasSum (complexCell (1:ℂ) z) ((lcRealSeed 1 z:ℝ):ℂ) at E
  rw [Q] at E
  have W:=E.unique V
  have X:=Complex.ofReal_injective W
  rw [X]
  field_simp [Z.1.ne']

#print axioms actual_complex_seed_log_bound
#print axioms actual_complex_seed_holomorphic
#print axioms actual_lc_unit_seed
end AdS5CFT4.SUSY.ComplexSpin
