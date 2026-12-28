import AdS5CFT4.Localization.SchurFlavorRegular
/-! # Actual paired finite truncations of the Schur q-Pochhammer ratio
The source's opposite complex roots are conjugate. After isolating
the scalar n=0 factor the matched-tail Pochhammer ratio has two
numerator factors and two denominator factors at every n≥1.
The literal finite truncations give the positive logarithmic weight,
and absolute logarithmic convergence gives their paired limit.
-/
noncomputable section
open Real Filter Finset Complex
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.SchurFlavor
def atom(q z:ℝ)(w:ℂ)(n:ℕ):ℂ:=
    (1-(qPower q n:ℂ)*w)^2/((1-(z*qPower q n:ℝ)*w)*(1-(qPower q n/z:ℝ)*w))
def matchedPartial(q z:ℝ)(w:ℂ)(D:ℕ):ℂ:=∏n∈range D,atom q z w n
theorem factor_pos{c:ℝ}(C:0≤c)(C1:c<1){w:ℂ}(W:‖w‖=1):0<‖1-(c:ℂ)*w‖:=
  (lt_of_lt_of_le (sub_pos.mpr C1) (norm_factor_bounds C W).1)
theorem q_factors_pos{q z:ℝ}(Q:0<q)(Z:q<z)(Z1:z<1){w:ℂ}(W:‖w‖=1)(n:ℕ):
    0<‖1-(qPower q n:ℂ)*w‖∧0<‖1-(z*qPower q n:ℝ)*w‖∧0<‖1-(qPower q n/z:ℝ)*w‖:=by
  have P:qPower q n≤q:=qpower_le Q (Z.trans Z1) n
  have P0:0<qPower q n:=qpower_pos Q n
  have Z0:0<z:=Q.trans Z
  refine ⟨factor_pos P0.le (P.trans_lt (Z.trans Z1)) W,
    factor_pos (by positivity) ?_ W,factor_pos (by positivity) ?_ W⟩
  · exact (mul_le_of_le_one_left P0.le Z1.le).trans_lt (P.trans_lt (Z.trans Z1))
  · exact (div_lt_iff₀ (Q.trans Z)).mpr (by simpa using P.trans_lt Z)
theorem atom_magnitude{q z:ℝ}(Q:0<q)(Z:q<z)(Z1:z<1){w:ℂ}(W:‖w‖=1)(n:ℕ):
    ‖atom q z w n‖=Real.exp (regularTerm q z w n):=by
  obtain ⟨A,B,C⟩:=q_factors_pos Q Z Z1 W n
  unfold atom regularTerm logFactor
  rw [norm_div,norm_pow,norm_mul,Real.exp_sub,Real.exp_sub,show (2:ℝ)*Real.log ‖1-(qPower q n:ℂ)*w‖=
    Real.log ‖1-(qPower q n:ℂ)*w‖+Real.log ‖1-(qPower q n:ℂ)*w‖ by ring,
    Real.exp_add,Real.exp_log A,Real.exp_log B,Real.exp_log C]
  ring
theorem partial_magnitude{q z:ℝ}(Q:0<q)(Z:q<z)(Z1:z<1){w:ℂ}(W:‖w‖=1)(D:ℕ):
    ‖matchedPartial q z w D‖=Real.exp (∑n∈range D,regularTerm q z w n):=by
  unfold matchedPartial
  rw [norm_prod,Real.exp_sum]
  apply prod_congr rfl
  intro n _
  exact atom_magnitude Q Z Z1 W n
theorem partial_magnitude_limit{q z:ℝ}(Q:0<q)(Z:q<z)(Z1:z<1){w:ℂ}(W:‖w‖=1):
    Tendsto (fun D:ℕ↦‖matchedPartial q z w D‖) atTop (𝓝 (Real.exp (regularLog q z w))):=by
  simp_rw [partial_magnitude Q Z Z1 W]
  exact Real.continuous_exp.continuousAt.tendsto.comp ((regular_summable Q Z le_rfl Z1.le W).of_norm.hasSum.tendsto_sum_nat)
theorem partial_conj(q z:ℝ)(w:ℂ)(D:ℕ):
    conj (matchedPartial q z w D)=matchedPartial q z (conj w) D:=by
  unfold matchedPartial atom
  simp only [map_prod,map_div₀,map_pow,map_sub,map_one,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_div]
theorem paired_partial{q z:ℝ}(Q:0<q)(Z:q<z)(Z1:z<1){w:ℂ}(W:‖w‖=1)(D:ℕ):
    matchedPartial q z w D*matchedPartial q z (conj w) D=(Real.exp (2*(∑n∈range D,regularTerm q z w n)):ℂ):=by
  rw [←partial_conj,Complex.mul_conj,←Complex.sq_norm,partial_magnitude Q Z Z1 W,show ∀a:ℝ,2*a=a+a by intro a;ring,
    Real.exp_add,pow_two]
theorem paired_tail_limit{q z:ℝ}(Q:0<q)(Z:q<z)(Z1:z<1){w:ℂ}(W:‖w‖=1):
    Tendsto (fun D:ℕ↦matchedPartial q z w D*matchedPartial q z (conj w) D) atTop
      (𝓝 (Real.exp (2*regularLog q z w):ℂ)):=by
  simp_rw [paired_partial Q Z Z1 W]
  have H:=(((regular_summable Q Z le_rfl Z1.le W).of_norm.hasSum.tendsto_sum_nat).const_mul 2)
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp H)
theorem atom_diagonal{q z:ℝ}(Q:0<q)(Z:q<z)(Z1:z<1)(n:ℕ):
    atom q z 1 n=(Real.exp (regularTerm q z 1 n):ℂ):=by
  have P:qPower q n≤q:=qpower_le Q (Z.trans Z1) n
  have P0:0<qPower q n:=qpower_pos Q n
  have A:0<1-qPower q n:=by linarith
  have B:0<1-z*qPower q n:=by
    have H:=mul_le_of_le_one_left P0.le Z1.le
    linarith
  have C:0<1-qPower q n/z:=by
    rw [sub_pos];exact (div_lt_iff₀ (Q.trans Z)).mpr (by simpa using P.trans_lt Z)
  have E:atom q z 1 n=(((1-qPower q n)^2/((1-z*qPower q n)*(1-qPower q n/z)):ℝ):ℂ):=by
    unfold atom;push_cast;ring
  have J:=atom_magnitude Q Z Z1 (w:=1) norm_one n
  rw [E,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at J
  rw [E]
  exact_mod_cast J
theorem diagonal_tail_limit{q z:ℝ}(Q:0<q)(Z:q<z)(Z1:z<1):
    Tendsto (fun D:ℕ↦matchedPartial q z 1 D) atTop (𝓝 (Real.exp (regularLog q z 1):ℂ)):=by
  have E(D:ℕ):matchedPartial q z 1 D=(Real.exp (∑n∈range D,regularTerm q z 1 n):ℂ):=by
    unfold matchedPartial
    rw [Real.exp_sum]
    push_cast
    exact prod_congr rfl (fun n _↦by simpa only [Complex.ofReal_exp] using atom_diagonal Q Z Z1 n)
  simp_rw [E]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp
    ((regular_summable Q Z le_rfl Z1.le (w:=1) norm_one).of_norm.hasSum.tendsto_sum_nat))
#print axioms paired_tail_limit
#print axioms diagonal_tail_limit
end AdS5CFT4.Localization.SchurFlavor
