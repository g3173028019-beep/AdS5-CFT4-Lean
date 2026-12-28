import AdS5CFT4.Perturbative.KonishiSpectralCut
import AdS5CFT4.Perturbative.BESBoseMoments

/-! Independent logarithmic part of the NNLO Konishi inclusive rate.
Use actual KL scale dependence, measured NLO constant, and the
independent finite-spin one/two-loop spectral coefficients. The
NNLO constant c₂ is deliberately not assigned by these data.
The second-order coefficient is a genuine real punctured limit,
not just a formal exponential series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSpectral
open Real Filter Set Asymptotics
open scoped Topology
open InclusiveBPS (punct id_lim)

def expRem (x:ℝ) := (exp x-1-x-x^2/2)/x^2

theorem expRem_zero : Tendsto expRem (𝓝 0) (𝓝 0):=by
  have H:=(Real.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero
  apply H.congr'
  exact Eventually.of_forall (fun x=>by unfold expRem;norm_num [Finset.sum_range_succ];ring)

theorem expRem_exact (x:ℝ) : exp x=1+x+x^2/2+x^2*expRem x:=by
  by_cases X:x=0
  · simp [X]
  · unfold expRem
    field_simp [X] <;>ring

def exponent (a b s:ℝ) := s*(a+b*s)
theorem exponent_zero (a b:ℝ):Tendsto (exponent a b) punct (𝓝 0):=by
  change Tendsto (fun s=>s*(a+b*s)) punct (𝓝 0)
  simpa using id_lim.mul ((id_lim.const_mul b).const_add a)

theorem exp_linear_jet (a b:ℝ) :
    Tendsto (fun s=>(exp (exponent a b s)-1)/s) punct (𝓝 a) := by
  have H:HasDerivAt (exponent a b) a 0 := by
    unfold exponent
    convert (hasDerivAt_id (0:ℝ)).mul (((hasDerivAt_id (0:ℝ)).const_mul b).const_add a) using 1 <;>simp
    funext s;rfl
  have T:=H.exp
  have D:HasDerivAt (fun s=>exp (exponent a b s)) a 0:=by simpa [exponent] using T
  have E:=D.tendsto_slope
  apply E.congr'
  exact Eventually.of_forall (fun s=>by simp [slope,exponent,div_eq_mul_inv,mul_comm])

theorem exp_second_jet (a b:ℝ) :
    Tendsto (fun s=>(exp (exponent a b s)-1-a*s)/s^2) punct (𝓝 (b+a^2/2)) := by
  have L:Tendsto (fun s:ℝ=>a+b*s) punct (𝓝 a):=by simpa using (id_lim.const_mul b).const_add a
  have E:=(((L.pow 2).div_const 2).const_add b).add ((L.pow 2).mul (expRem_zero.comp (exponent_zero a b)))
  simp only [mul_zero,add_zero,zero_add] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have S:s≠0:=hs
  rw [expRem_exact (exponent a b s)]
  simp only [Function.comp_apply]
  unfold exponent
  field_simp [S] <;>ring

theorem actual_NNLO_log_limit (L c₂:ℝ) :
    Tendsto (fun s=>(normalizedRate c₂ L s-1-s*(12*L-28))/s^2) punct
      (𝓝 (c₂+72*L^2-384*L)) := by
  have E:=exp_second_jet (12*L) (-48*L)
  have A:=exp_linear_jet (12*L) (-48*L)
  have C:Tendsto (fun s=>exp (exponent (12*L) (-48*L) s)) punct (𝓝 1):=by
    simpa only [exp_zero,Function.comp_def] using continuous_exp.continuousAt.tendsto.comp
      (exponent_zero (12*L) (-48*L))
  have T:=(E.sub (A.const_mul 28)).add (C.const_mul c₂)
  rw [show -48*L+(12*L)^2/2-28*(12*L)+c₂*1=c₂+72*L^2-384*L by ring] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have S:s≠0:=hs
  unfold normalizedRate anomaly exponent
  rw [show s*(12*L+ -48*L*s)=(12*s-48*s^2)*L by ring]
  field_simp [S] <;>ring

/-- Match the independent source Eq.5.36 at arbitrary log scale:
only its scale-dependent coefficients are recovered. -/
theorem source_log_part (L:ℝ) :
    let c₂:=508+72*π^2+336*BES.zeta 3
    Tendsto (fun s=>(normalizedRate c₂ L s-1-s*(12*L-28))/s^2) punct
      (𝓝 (72*L^2-384*L+c₂)) := by
  dsimp only
  convert actual_NNLO_log_limit L _ using 2 <;>ring

#print axioms actual_NNLO_log_limit
#print axioms source_log_part
end AdS5CFT4.Perturbative.KonishiSpectral
