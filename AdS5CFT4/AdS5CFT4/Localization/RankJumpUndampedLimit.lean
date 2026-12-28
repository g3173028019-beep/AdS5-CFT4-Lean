import AdS5CFT4.Localization.RankJumpUndampedMoments
/-! Fixed flux and fixed remaining color rank, not a planar
saddle: the actual shifted Weyl polynomial source under the
original Gaussian factor exp(−h∑a²) converges as h→0+ to the
finite undamped ensemble. The partition limit is nonzero. -/
noncomputable section
open Real Finset Set Filter MeasureTheory MvPolynomial
open scoped Topology
namespace AdS5CFT4.Localization.RankJumpShifted
variable {N:ℕ}

def raw(odd:Bool)(m:ℕ)(p:MvPolynomial (Fin N) ℝ)(x:cartan N):ℝ:=
  weylWeight x*eval x p*matrixWeight odd m 1 x
def regulator(h:ℝ)(x:cartan N):ℝ:=exp (-h*∑i:Fin N,(x i)^2)
def regulated(odd:Bool)(m:ℕ)(p:MvPolynomial (Fin N) ℝ)(h:ℝ):ℝ:=
  ∫x:cartan N,raw odd m p x*regulator h x
def momentRatio(odd:Bool)(m:ℕ)(p:MvPolynomial (Fin N) ℝ)(h:ℝ):ℝ:=
  regulated odd m p h/regulated odd m (1:MvPolynomial (Fin N) ℝ) h

theorem weyl_cont:Continuous (weylWeight:cartan N→ℝ):=by
  rw [show (weylWeight:cartan N→ℝ)=(fun x=>(∏i:Fin N,∏j∈Finset.Ioi i,(x j-x i))^2) from funext weylWeight_differences]
  fun_prop
theorem raw_meas(odd:Bool)(m:ℕ)(p:MvPolynomial (Fin N) ℝ):Measurable (raw odd m p):=
  (weyl_cont.measurable.mul (polynomial_measurable p)).mul (matrix_measurable odd m 1)
theorem regulated_limit(odd:Bool)(m:ℕ)(p:MvPolynomial (Fin N) ℝ):
    Tendsto (regulated odd m p) (𝓝[>] (0:ℝ)) (𝓝 (regulated odd m p 0)):=by
  have M:Integrable (raw odd m p) :=by
    rw [volume_pi]
    exact actual_undamped_weyl_I odd m p
  apply tendsto_integral_filter_of_dominated_convergence (fun x:cartan N=>‖raw odd m p x‖)
  · exact Eventually.of_forall (fun h=>((raw_meas odd m p).mul (by unfold regulator;fun_prop)).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with h H
    apply Eventually.of_forall
    intro x
    change ‖raw odd m p x*regulator h x‖≤‖raw odd m p x‖
    rw [norm_mul,Real.norm_eq_abs (regulator h x),abs_of_pos (show 0 < regulator h x from exp_pos _)]
    apply mul_le_of_le_one_right (norm_nonneg _)
    unfold regulator
    apply exp_le_one_iff.mpr
    have P:0≤∑i:Fin N,(x i)^2:=sum_nonneg (fun _ _=>sq_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr H.out.le) P
  · exact M.norm
  · apply Eventually.of_forall
    intro x
    have K:Continuous (fun h:ℝ=>raw odd m p x*regulator h x):=by unfold regulator;fun_prop
    exact (K.continuousAt.tendsto (x:=0)).mono_left nhdsWithin_le_nhds

theorem raw_one_nonneg(odd:Bool)(m:ℕ)(x:cartan N):
    0≤raw odd m (1:MvPolynomial (Fin N) ℝ) x:=by
  simp only [raw,map_one,mul_one]
  exact mul_nonneg (sq_nonneg _) (matrix_pos odd m 1 x).le

theorem undamped_positive(N:ℕ)(odd:Bool)(m:ℕ):0<regulated odd m (1:MvPolynomial (Fin N) ℝ) 0:=by
  unfold regulated
  simp only [regulator,neg_zero,zero_mul,exp_zero,mul_one]
  have M:Integrable (raw odd m (1:MvPolynomial (Fin N) ℝ)):=by
    rw [volume_pi];exact actual_undamped_weyl_I odd m 1
  rw [integral_pos_iff_support_of_nonneg (raw_one_nonneg odd m) M]
  have E:Function.support (raw odd m (1:MvPolynomial (Fin N) ℝ))=(weylWeight:cartan N→ℝ) ⁻¹' Ioi 0:=by
    ext x
    rw [Function.mem_support,Set.mem_preimage,Set.mem_Ioi]
    simp only [raw,map_one,mul_one,mul_ne_zero_iff]
    exact ⟨fun W=>lt_of_le_of_ne (sq_nonneg _) W.1.symm,fun W=>⟨W.ne',(matrix_pos odd m 1 x).ne'⟩⟩
  rw [E]
  have U:IsOpen ((weylWeight:cartan N→ℝ) ⁻¹' Ioi 0):=isOpen_Ioi.preimage weyl_cont
  apply U.measure_pos volume
  refine ⟨fun i:Fin N=>(i.val:ℝ),?_⟩
  rw [Set.mem_preimage,Set.mem_Ioi,weylWeight_pos_iff]
  intro i j H
  change (i.val:ℝ)=(j.val:ℝ) at H
  exact Fin.ext (by exact_mod_cast H)

theorem normalized_limit(odd:Bool)(m:ℕ)(p:MvPolynomial (Fin N) ℝ):
    Tendsto (momentRatio odd m p) (𝓝[>] (0:ℝ)) (𝓝 (momentRatio odd m p 0)):=
  (regulated_limit odd m p).div (regulated_limit odd m (1:MvPolynomial (Fin N) ℝ))
    (undamped_positive N odd m).ne'

#print axioms regulated_limit
#print axioms undamped_positive
#print axioms normalized_limit
end AdS5CFT4.Localization.RankJumpShifted
