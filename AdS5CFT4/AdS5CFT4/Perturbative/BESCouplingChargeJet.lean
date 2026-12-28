import AdS5CFT4.Perturbative.BESCouplingCoefficientJet

/-! Actual derivative of the normalized radical inverse-Zhukovsky
charges with respect to real coupling. A uniform |a_g'|≤2
keeps the complete charge-index derivative series summable. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set Filter MeasureTheory MagnonRep
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem jPrime_cont(n:ℕ):Continuous (jPrime n):=
  (allJ_cont n).sub (allJ_cont (n+2))

theorem coefficientG_cont(n m:ℕ):Continuous (fun g=>coefficientGJet g n m):=by
  unfold coefficientGJet
  apply Continuous.const_mul
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun t=>8*(|g|+1)*boseMoment 1 t)
  · exact Eventually.of_forall (fun a=>(kernelG_meas a n m).aestronglyMeasurable)
  · filter_upwards [Metric.ball_mem_nhds g zero_lt_one] with a A
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    have U:|a-g|<1:=by simpa [Real.dist_eq] using A
    have W:|a|≤|a-g|+|g|:=by simpa using abs_add_le (a-g) g
    exact (kernelG_bound a n m T).trans (mul_le_mul_of_nonneg_right (by linarith) (bose_nonneg 1 T))
  · exact (bose_L1 1 (by decide)).const_mul _
  · exact ae_of_all _ (fun t=>by
      have A(k:ℕ):Continuous (fun a:ℝ=>allJ k (a*t)):=(allJ_cont k).comp (continuous_id.mul continuous_const)
      have B(k:ℕ):Continuous (fun a:ℝ=>jPrime k (a*t)):=(jPrime_cont k).comp (continuous_id.mul continuous_const)
      have C:Continuous (fun a:ℝ=>allKernelG a n m t):=
        (((B n).mul (A (m+1))).add ((A (n+1)).mul (B m))).div_const _
      exact C.continuousAt.tendsto)

theorem coefficient_smooth(n m:ℕ):ContDiff ℝ 1 (fun g=>allCoefficient g n m):=by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun g=>(actual_coefficientG_jet g n m).differentiableAt,?_⟩
  have E:(fun g=>deriv (fun a=>allCoefficient a n m) g)=fun g=>coefficientGJet g n m:=
    funext (fun g=>(actual_coefficientG_jet g n m).deriv)
  change Continuous (fun g=>deriv (fun a=>allCoefficient a n m) g)
  rw [E]
  exact coefficientG_cont n m

theorem energy_g_jet(g p:ℝ):HasDerivAt (fun a=>energy a p)
    (16*g*Real.sin (p/2)^2/energy g p) g:=by
  have H:HasDerivAt (fun a:ℝ=>1+16*a^2*Real.sin (p/2)^2) (32*g*Real.sin (p/2)^2) g:=by
    convert (((((hasDerivAt_id g).pow 2).const_mul 16).mul_const (Real.sin (p/2)^2)).const_add 1) using 1
    <;> simp [Pi.pow_apply,id_eq] <;>ring <;> exact Or.inl trivial
  have J:HasDerivAt (fun a=>energy a p) (32*g*Real.sin (p/2)^2/(2*energy g p)) g:=
    H.sqrt (by positivity:1+16*g^2*Real.sin (p/2)^2≠0)
  convert J using 1
  field_simp [(energy_pos g p).ne']
  <;>ring

def ampG(g p:ℝ):ℝ:=4*Real.sin (p/2)/(energy g p*(1+energy g p))

theorem amp_g_jet(g p:ℝ):HasDerivAt (fun a=>amplitude a p) (ampG g p) g:=by
  have E:=energy_g_jet g p
  have H:HasDerivAt (fun a:ℝ=>4*a*Real.sin (p/2)) (4*Real.sin (p/2)) g:=by
    convert ((hasDerivAt_id g).const_mul 4).mul_const (Real.sin (p/2)) using 1
    · funext a;simp [id_eq,mul_comm]
    · norm_num
  have N:1+energy g p≠0:=by linarith [energy_ge_one g p]
  have I:=H.div (E.const_add 1) N
  convert I using 1
  · funext a
    unfold amplitude ρ
    simp only [Pi.div_apply]
    ring
  · unfold ampG
    field_simp [(energy_pos g p).ne',N]
    have Q:(energy g p)^2=1+16*g^2*Real.sin (p/2)^2:=by unfold energy;exact Real.sq_sqrt (by positivity)
    linear_combination -Real.sin (p/2)*Q

theorem ampG_bound(g p:ℝ):|ampG g p|≤2:=by
  have E:0<energy g p*(1+energy g p):=mul_pos (energy_pos g p) (by linarith [energy_ge_one g p])
  unfold ampG
  rw [abs_div,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4),abs_of_pos E]
  apply (div_le_iff₀ E).mpr
  nlinarith [abs_sin_le_one (p/2),energy_ge_one g p,sq_nonneg (energy g p-1)]

def chargeG(g p:ℝ)(n:ℕ):ℝ:=
    2*(amplitude g p)^n*Real.sin (((n:ℝ)+1)*(p/2))*ampG g p

theorem actual_chargeG_jet(g p:ℝ)(n:ℕ):HasDerivAt (fun a=>chargeReal a p n) (chargeG g p n) g:=by
  have H:=((((amp_g_jet g p).pow (n+1)).const_mul 2).mul_const (Real.sin (((n:ℝ)+1)*(p/2)))).div_const ((n:ℝ)+1)
  convert H using 1
  · rfl
  · unfold chargeG
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp [show (n:ℝ)+1≠0 by positivity]
    <;>ring

theorem chargeG_half_bound(g p:ℝ)(n:ℕ)(A:|amplitude g p|≤1/2):
    |chargeG g p n|≤4*(1/2:ℝ)^n:=by
  unfold chargeG
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num:(0:ℝ)<2)]
  calc
    _≤2*(1/2:ℝ)^n*1*2:=by
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) A _) (by norm_num)) (abs_sin_le_one _) (abs_nonneg _) (by positivity))
        (ampG_bound _ _) (abs_nonneg _) (by positivity)
    _=_:=by ring

#print axioms coefficient_smooth
#print axioms amp_g_jet
#print axioms actual_chargeG_jet
end AdS5CFT4.Perturbative.BES
