import AdS5CFT4.Perturbative.BMNTwoLoopEigenvector
import AdS5CFT4.Perturbative.PPWaveFock

/-! # The second BMN coefficient from independent gauge and string calculations

The finite-J corrected trace eigenpair was obtained from the actual range-two
Hamiltonian, not an all-loop dispersion ansatz. Hold λ′=λ/J² fixed as the
order-by-order normalization. The string-side coefficient is the genuine
level-matched pp-wave two-mode Fock energy. This identifies the quadratic
formal coefficient, not an interchange of a full coupling series and J→∞. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN.TwoLoop
open Real Filter PPWave
open scoped Topology
set_option linter.unusedSimpArgs false

def gaugeQuadratic (J m : ℕ) := (J:ℝ)^4/(16*π^2)^2*shift J m

theorem exact_gaugeQuadratic (J m : ℕ) :
    gaugeQuadratic J m= -(gaugeCoefficient J m)^2/4*(1+4*cos (angle J m)^2/((J:ℝ)+1)) :=by
  unfold gaugeQuadratic gaugeCoefficient shift;ring

theorem gauge_limit (m : ℕ) : Tendsto (fun J : ℕ=>gaugeQuadratic J m) atTop (𝓝 (-(m:ℝ)^4/4)) :=by
  have j : Tendsto (fun J : ℕ=>1/((J:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have a : Tendsto (fun J : ℕ=>angle J m) atTop (𝓝 0):=by simpa [angle,div_eq_mul_inv] using j.const_mul (π*m)
  have C:= ((Real.continuous_cos.tendsto 0).comp a).pow 2
  have F:=((tendsto_const_nhds (x:=(1:ℝ))).add ((C.const_mul 4).mul j))
  simp only [mul_zero,add_zero] at F
  have H:=((gauge_BMN_limit m).pow 2).neg.div_const 4 |>.mul F
  rw [show -((m:ℝ)^2)^2/4*1= -(m:ℝ)^4/4 by ring] at H
  apply H.congr;intro J;rw [exact_gaugeQuadratic];dsimp only [Function.comp_apply];ring

theorem string_quadratic (m : ℕ) :
    Tendsto (fun g : ℝ=>(stringPair m g-2-g*(m:ℝ)^2)/g^2) (𝓝[≠] 0) (𝓝 (-(m:ℝ)^4/4)) :=by
  let M : ℝ:=(m:ℝ)^2
  let w : ℝ→ℝ:=fun g=>sqrt (1+g*M)
  have hc : Continuous (fun g : ℝ=>1+g*M):=by fun_prop
  have h0 : Tendsto (fun g : ℝ=>1+g*M) (𝓝 0) (𝓝 1):=by simpa using hc.tendsto 0
  have hw : Tendsto w (𝓝 0) (𝓝 1):=by simpa [w,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h0
  have H:=((tendsto_const_nhds (x:=M)).div (hw.add_const 1) (by norm_num)).pow 2 |>.neg
  rw [show -(M/(1+1))^2= -(m:ℝ)^4/4 by dsimp [M];ring] at H
  apply (H.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))).congr'
  filter_upwards [(h0.eventually_const_lt zero_lt_one).filter_mono (nhdsWithin_le_nhds (s:={0}ᶜ)),self_mem_nhdsWithin] with g a n
  have N : g≠0:=n
  have W : (w g)^2=1+g*M:=Real.sq_sqrt a.le
  have B : w g+1≠0:=by dsimp [w];positivity
  have e : (w g-1)/g=M/(w g+1):=(div_eq_div_iff N B).2 (by nlinarith)
  change -(M/(w g+1))^2=(2*w g-2-g*M)/g^2
  rw [←e,show 2*w g-2-g*M= -(w g-1)^2 by nlinarith]
  ring

theorem from_independent_sides {m : ℕ} (M : 0<m) :
    (∀g : ℝ,0≤1+g*(m:ℝ)^2→
      let w:=sqrt (1+g*(m:ℝ)^2)
      PPWave.level m PPWave.pairVector=0 ∧ AdS5CFT4.Protected.Gaussian.inner PPWave.pairVector PPWave.pairVector=1 ∧
      PPWave.pairedH w PPWave.pairVector=MvPolynomial.C ((stringPair m g:ℝ):ℂ)*PPWave.pairVector) ∧
    Tendsto (fun J : ℕ=>gaugeQuadratic J m) atTop (𝓝 (-(m:ℝ)^4/4)) ∧
    Tendsto (fun g : ℝ=>(stringPair m g-2-g*(m:ℝ)^2)/g^2) (𝓝[≠] 0) (𝓝 (-(m:ℝ)^4/4)) :=by
  refine ⟨?_,gauge_limit m,string_quadratic m⟩
  intro g h
  exact PPWave.genuine_worldsheet_pair m M h (Real.sqrt_nonneg _) ((PPWave.standing_frequency h (Real.sqrt_nonneg _)).2 rfl)

end AdS5CFT4.Perturbative.BMN.TwoLoop
#print axioms AdS5CFT4.Perturbative.BMN.TwoLoop.from_independent_sides
