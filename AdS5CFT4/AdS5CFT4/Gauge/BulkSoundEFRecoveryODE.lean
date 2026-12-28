import AdS5CFT4.Gauge.BulkSoundEFRegularBand
import Mathlib.Analysis.Matrix.Normed
/-! The trace-free EF recovery system is a genuine bounded affine
ODE in a horizon neighborhood of each nonzero acoustic branch
frequency. Given an actual exterior EF solution with the regular
master derivative, no component may diverge on approach to r=1.
The extension below is C¹ from the exterior; C² requires a
separate horizon derivative estimate. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF
open Matrix Complex Filter Set
open scoped Topology BigOperators Matrix.Norms.Elementwise
abbrev V:=Fin 3→ℂ
abbrev M:=Matrix (Fin 3) (Fin 3) ℂ

def sourceMatrix(r s p:ℂ):M:=
  ![![-12*r^2,-6*p*r,-p^2],![-3*p*r,0,-p*s],![0,0,4*p^2/r^5]]
def coefficient(r s p:ℂ):M:=(recoverMatrix r s p)⁻¹*sourceMatrix r s p
def forcing(r s p m:ℂ):V:=(recoverMatrix r s p)⁻¹*ᵥ ![0,0,m]
def slope(r s p m:ℂ)(v:V):V:=coefficient r s p*ᵥv+forcing r s p m

theorem actual_source_matrix(r s p a b c m:ℂ):
    recoverSource r s p (tracefree a b c) m=
      sourceMatrix r s p*ᵥ ![a,b,c]+![0,0,m]:=by
  ext i
  fin_cases i <;>norm_num [recoverSource,sourceMatrix,tracefree,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ] <;>ring

theorem actual_slope_solve {r s p:ℂ}(hn:(recoverMatrix r s p).det≠0)
    (a b c m:ℂ)(D:V)(eq:recoverMatrix r s p*ᵥD=recoverSource r s p (tracefree a b c) m):
    D=slope r s p m ![a,b,c]:=by
  have E:=congrArg (fun v=>((recoverMatrix r s p)⁻¹)*ᵥv) eq
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
    Matrix.one_mulVec,actual_source_matrix,Matrix.mulVec_add,Matrix.mulVec_mulVec] at E
  exact E

private theorem cont_rec_at {r:ℝ}(rn:r≠0)(s p:ℂ):ContinuousAt (fun t:ℝ=>recoverMatrix t s p) r:=by
  have C:ContinuousAt (fun t:ℝ=>(t:ℂ)) r:=continuous_ofReal.continuousAt
  have N:(r:ℂ)≠0:=ofReal_ne_zero.mpr rn
  apply continuousAt_pi.mpr;intro i
  apply continuousAt_pi.mpr;intro j
  fin_cases i <;>fin_cases j <;>norm_num [recoverMatrix,F] <;>
    fun_prop (disch:=first | exact N | positivity)

private theorem cont_src_at {r:ℝ}(rn:r≠0)(s p:ℂ):ContinuousAt (fun t:ℝ=>sourceMatrix t s p) r:=by
  have C:ContinuousAt (fun t:ℝ=>(t:ℂ)) r:=continuous_ofReal.continuousAt
  have N:(r:ℂ)≠0:=ofReal_ne_zero.mpr rn
  apply continuousAt_pi.mpr;intro i
  apply continuousAt_pi.mpr;intro j
  fin_cases i <;>fin_cases j <;>norm_num [sourceMatrix] <;>
    fun_prop (disch:=first | exact N | positivity)

theorem actual_inverse_cont_at {r:ℝ}(rn:r≠0)(s p:ℂ)(hn:(recoverMatrix r s p).det≠0):
    ContinuousAt (fun t:ℝ=>(recoverMatrix t s p)⁻¹) r:=by
  have ri:ContinuousAt Ring.inverse (recoverMatrix r s p).det:=by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hn
  exact (continuousAt_matrix_inv _ ri).comp (f:=fun t:ℝ=>recoverMatrix t s p) (cont_rec_at rn s p)

theorem coeff_cont_at {r:ℝ}(rn:r≠0)(s p:ℂ)(hn:(recoverMatrix r s p).det≠0):
    ContinuousAt (fun t:ℝ=>coefficient t s p) r:=by
  unfold coefficient
  exact (actual_inverse_cont_at rn s p hn).mul (cont_src_at rn s p)

set_option maxHeartbeats 500000 in
theorem tendsto_mv {l:Filter ℝ}{A:ℝ→M}{x:ℝ→V}{M0:M}{x0:V}
    (HA:Tendsto A l (𝓝 M0))(HX:Tendsto x l (𝓝 x0)):
    Tendsto (fun t=>A t*ᵥx t) l (𝓝 (M0*ᵥx0)):=by
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  have H(j:Fin 3):Tendsto (fun t=>A t i j*x t j) l (𝓝 (M0 i j*x0 j)):=by
    have Aij:Tendsto (fun t=>A t i j) l (𝓝 (M0 i j)):=by
      have P:Continuous (fun z:M=>z i j):=(continuous_apply j).comp (continuous_apply i)
      exact (P.tendsto M0).comp HA
    have Xj:Tendsto (fun t=>x t j) l (𝓝 (x0 j)):=(tendsto_pi_nhds.mp HX j)
    exact Aij.mul Xj
  exact (H 0).add ((H 1).add (H 2))

theorem forcing_limit {s p:ℂ}(hn:(recoverMatrix 1 s p).det≠0)
    {m:ℝ→ℂ}{m1:ℂ}(hm:Tendsto m (𝓝[>] 1) (𝓝 m1)):
    Tendsto (fun r:ℝ=>forcing r s p (m r)) (𝓝[>] 1) (𝓝 (forcing 1 s p m1)):=by
  have M: Tendsto (fun t:ℝ=>(recoverMatrix t s p)⁻¹) (𝓝[>] 1)
      (𝓝 ((recoverMatrix 1 s p)⁻¹)) :=
    (actual_inverse_cont_at (by norm_num) s p hn).tendsto.mono_left nhdsWithin_le_nhds
  have V:Tendsto (fun t:ℝ=>(![0,0,m t]:V)) (𝓝[>] 1) (𝓝 (![0,0,m1]:V)):=by
    apply tendsto_pi_nhds.mpr;intro i;fin_cases i <;>first | exact tendsto_const_nhds | exact hm
  unfold forcing
  exact tendsto_mv M V

theorem matrix_vector_bound(A:M)(x:V):
    ‖A*ᵥx‖≤3*‖A‖*‖x‖:=by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  unfold Matrix.mulVec dotProduct
  apply (norm_sum_le _ _).trans
  calc ∑ j:Fin 3, ‖A i j*x j‖ ≤ ∑ _j:Fin 3, ‖A‖*‖x‖:=by
        apply Finset.sum_le_sum;intro j _
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i))
          (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _)
       _ = _ := by norm_num [Fin.sum_univ_succ];ring

theorem actual_recover_C1_limit {s p:ℂ}(hn:(recoverMatrix 1 s p).det≠0)
    {m:ℝ→ℂ}{m1:ℂ}(hm:Tendsto m (𝓝[>] 1) (𝓝 m1))
    {R:ℝ}(rp:1<R){Y:ℝ→V}
    (ode:∀r∈Ioc (1:ℝ) R,HasDerivAt Y (slope r s p (m r) (Y r)) r):
    ∃ Y1:V,Tendsto Y (𝓝[>] 1) (𝓝 Y1) ∧
      Tendsto (fun r=>deriv Y r) (𝓝[>] 1) (𝓝 (slope 1 s p m1 Y1)) ∧
      HasDerivWithinAt (fun r=>if r=1 then Y1 else Y r)
        (slope 1 s p m1 Y1) (Ici 1) 1:=by
  have C:=coeff_cont_at (show (1:ℝ)≠0 by norm_num) s p hn
  have F:=forcing_limit hn hm
  let K:ℝ:=3*(‖coefficient 1 s p‖+1)
  let B:ℝ:=‖forcing 1 s p m1‖+1
  have kp:0<K:=by dsimp [K];positivity
  have bp:0<B:=by dsimp [B];positivity
  have A:∀ᶠ (r:ℝ) in 𝓝[>] (1:ℝ),‖coefficient r s p‖<‖coefficient 1 s p‖+1:=
    nhdsWithin_le_nhds (C.norm.tendsto.eventually (gt_mem_nhds (by norm_num)))
  have BF:∀ᶠ (r:ℝ) in 𝓝[>] (1:ℝ),‖forcing r s p (m r)‖<B:=by
    exact (F.norm.eventually (gt_mem_nhds (by dsimp [B];linarith)))
  have O:∀ᶠ (r:ℝ) in 𝓝[>] (1:ℝ),r≤R ∧ ‖coefficient r s p‖≤‖coefficient 1 s p‖+1 ∧
      ‖forcing r s p (m r)‖≤B:=by
    filter_upwards [A,BF,Ioc_mem_nhdsGT rp] with r ha hb hr
    exact ⟨hr.2,ha.le,hb.le⟩
  obtain ⟨b,bb,OB⟩:=mem_nhdsGT_iff_exists_Ioc_subset.mp O
  let β:=min b (1+1/(2*K))
  have βp:1<β:=lt_min bb (by linarith [div_pos (show (1:ℝ)>0 by norm_num) (show 0<2*K by positivity)])
  have βb:β≤b:=min_le_left _ _
  have short:(β-1)*K≤1/2:=by
    have P:=min_le_right b (1+1/(2*K))
    have E:β-1≤1/(2*K):=by linarith
    have T:0<2*K:=by positivity
    have Q: (β-1)*(2*K)≤1:=(le_div_iff₀ T).mp E
    nlinarith only [Q]
  have Bd(r:ℝ)(hr:r∈Ioc (1:ℝ) β):r≤R ∧ ‖coefficient r s p‖≤‖coefficient 1 s p‖+1 ∧
      ‖forcing r s p (m r)‖≤B:=OB ⟨hr.1,hr.2.trans βb⟩
  have D(r:ℝ)(hr:r∈Ioc (1:ℝ) β):DifferentiableAt ℝ Y r:=
    (ode r ⟨hr.1,(Bd r hr).1⟩).differentiableAt
  have Q(r:ℝ)(hr:r∈Ioc (1:ℝ) β):‖deriv Y r‖≤K*‖Y r‖+B:=by
    rw [(ode r ⟨hr.1,(Bd r hr).1⟩).deriv]
    unfold slope
    apply (norm_add_le _ _).trans
    have E:=matrix_vector_bound (coefficient r s p) (Y r)
    have T:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Bd r hr).2.1 (by norm_num:0≤(3:ℝ)))
      (norm_nonneg (Y r))
    exact add_le_add (E.trans T) (Bd r hr).2.2
  obtain ⟨Y1,lim⟩:=short_band_continuous_limit βp kp.le bp.le short D Q
  have DA:Tendsto (fun r:ℝ=>coefficient r s p) (𝓝[>] 1) (𝓝 (coefficient 1 s p)):=
    C.tendsto.mono_left nhdsWithin_le_nhds
  have SD:Tendsto (fun r:ℝ=>slope r s p (m r) (Y r)) (𝓝[>] 1) (𝓝 (slope 1 s p m1 Y1)):=
    (tendsto_mv DA lim).add F
  have DY:Tendsto (fun r=>deriv Y r) (𝓝[>] 1) (𝓝 (slope 1 s p m1 Y1)):=by
    apply SD.congr'
    filter_upwards [Ioc_mem_nhdsGT rp] with r hr
    exact (ode r hr).deriv.symm
  refine ⟨Y1,lim,DY,?_⟩
  let T:=fun r:ℝ=>if r=1 then Y1 else Y r
  have Te:T=ᶠ[𝓝[>] (1:ℝ)] Y:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact if_neg (ne_of_gt (show 1<r from hr))
  have C0:ContinuousWithinAt T (Ioc (1:ℝ) R) 1:=by
    unfold ContinuousWithinAt
    rw [show T 1=Y1 by simp [T]]
    exact (lim.congr' Te.symm).mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)
  have Diff:∀r∈Ioc (1:ℝ) R,T=ᶠ[𝓝 r] Y:=by
    intro r hr
    filter_upwards [lt_mem_nhds hr.1] with t ht
    exact if_neg ht.ne'
  have dT: DifferentiableOn ℝ T (Ioc (1:ℝ) R):=fun r hr=>
    ((ode r hr).congr_of_eventuallyEq (Diff r hr)).differentiableAt.differentiableWithinAt
  have TL:Tendsto (fun r=>deriv T r) (𝓝[>] 1) (𝓝 (slope 1 s p m1 Y1)):=by
    apply DY.congr'
    filter_upwards [Ioc_mem_nhdsGT rp] with r hr
    exact (Diff r hr).deriv_eq.symm
  exact hasDerivWithinAt_Ici_of_tendsto_deriv dT C0 (Ioc_mem_nhdsGT rp) TL

#print axioms actual_slope_solve
#print axioms matrix_vector_bound
#print axioms actual_recover_C1_limit
end AdS5CFT4.Gauge.BulkSound.EF
