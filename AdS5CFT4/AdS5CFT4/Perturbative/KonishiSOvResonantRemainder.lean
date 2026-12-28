import AdS5CFT4.Perturbative.KonishiSOvResonantPhysical

/-! Conditional physical lowest real-side moment residue, with the
actual Q-dependent remainder after homogeneous subtraction. All
unknown QSC solution data and uniform residual integrability are
explicit hypotheses. This does not analytically continue a divergent
original series, nor infer the full bottom determinant's residue. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open MeasureTheory Filter Complex Real
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem actual_moving_growing_residue(p:ℕ){g:ℝ}(G:0<g)(A B:ℝ→ℂ)(A0 B0:ℂ)
    (HA:Tendsto A (𝓝[<] 0) (𝓝 A0))(HB:Tendsto B (𝓝[<] 0) (𝓝 B0)):
    Tendsto (fun ε:ℝ=>((-2*ε:ℝ):ℂ)*growingMoment p g (A ε) (B ε) ε) (𝓝[<] 0)
      (𝓝 (-2*Complex.I*(g:ℂ)^(2*p+2)*B0)):=by
  have R:Tendsto (fun ε:ℝ=>((-2*ε:ℝ):ℂ)*(radialTower ε:ℝ)) (𝓝[<] 0)
      (𝓝 ((2*π:ℝ):ℂ)):=by
    simpa only [Function.comp_def,Complex.ofReal_mul] using Complex.continuous_ofReal.continuousAt.tendsto.comp actual_radial_residue
  have T:=((HA.mul actual_angular_residue).sub (HB.mul R)).const_mul (Complex.I/((g*π:ℝ):ℂ)*(g:ℂ)^(2*p+3))
  have E:Complex.I/((g*π:ℝ):ℂ)*(g:ℂ)^(2*p+3)*(A0*0-B0*((2*π:ℝ):ℂ))=
      -2*Complex.I*(g:ℂ)^(2*p+2)*B0:=by
    rw [show 2*p+3=2*p+2+1 by omega,pow_succ]
    push_cast
    field_simp [show (g:ℂ)≠0 by exact_mod_cast G.ne',show (π:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero] <;>ring
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with ε E0
  change Complex.I/((g*π:ℝ):ℂ)*(g:ℂ)^(2*p+3)*(A ε*(((-2*ε:ℝ):ℂ)*angularTower ε)-
    B ε*(((-2*ε:ℝ):ℂ)*(radialTower ε:ℝ)))=_
  rw [actual_growing_moment p g (A ε) (B ε) E0]
  ring

def firstResidual(Q T:ℝ→ShiftedQ)(p:ℕ)(g:ℝ)(A B:ℝ→ℂ)(ε:ℝ)(a:ℕ)(u:ℝ):ℂ:=
  rawMomentKernel (Q ε) (T ε) g p 0 0 (a+1) u-growingKernel p g (A ε) (B ε) ε a u
def residualMass(Q T:ℝ→ShiftedQ)(p:ℕ)(g:ℝ)(A B:ℝ→ℂ)(ε:ℝ):ℝ:=
  ∑'a:ℕ,∫u:ℝ,‖firstResidual Q T p g A B ε a u‖
def residualMoment(Q T:ℝ→ShiftedQ)(p:ℕ)(g:ℝ)(A B:ℝ→ℂ)(ε:ℝ):ℂ:=
  Complex.I/((g*π:ℝ):ℂ) * ∑'a:ℕ,∫u:ℝ,firstResidual Q T p g A B ε a u

theorem exact_subtracted_lowest(Q T:ℝ→ShiftedQ)(p:ℕ)(g:ℝ)(A B:ℝ→ℂ){ε:ℝ}(E:ε<0)
    (I:∀a,Integrable (firstResidual Q T p g A B ε a))
    (S:Summable (fun a:ℕ=>∫u:ℝ,‖firstResidual Q T p g A B ε a u‖)):
    (∀a,Integrable (rawMomentKernel (Q ε) (T ε) g p 0 0 (a+1))) ∧
    Summable (fun a:ℕ=>‖momentTerm (Q ε) (T ε) g p 0 0 (a+1)‖) ∧
    rawMoment (Q ε) (T ε) g p 0 0=growingMoment p g (A ε) (B ε) ε+residualMoment Q T p g A B ε ∧
    ‖residualMoment Q T p g A B ε‖≤‖Complex.I/((g*π:ℝ):ℂ)‖*residualMass Q T p g A B ε:=by
  let R:=fun a:ℕ=>∫u:ℝ,firstResidual Q T p g A B ε a u
  let W:=fun a:ℕ=>∫u:ℝ,growingKernel p g (A ε) (B ε) ε a u
  have T0:∀a,Integrable (growingKernel p g (A ε) (B ε) ε a):=
    growing_integral_L1 p g (A ε) (B ε) E.le
  have X:∀a u,rawMomentKernel (Q ε) (T ε) g p 0 0 (a+1) u=
      firstResidual Q T p g A B ε a u+growingKernel p g (A ε) (B ε) ε a u:=by
    intro a u;unfold firstResidual;ring
  have T1:∀a,Integrable (rawMomentKernel (Q ε) (T ε) g p 0 0 (a+1)):=by
    intro a;change Integrable (fun u:ℝ=>rawMomentKernel (Q ε) (T ε) g p 0 0 (a+1) u)
    simp_rw [X];exact (I a).add (T0 a)
  have Y:∀a,momentTerm (Q ε) (T ε) g p 0 0 (a+1)=R a+W a:=by
    intro a;unfold momentTerm R W
    simp_rw [X];rw [integral_add (I a) (T0 a)]
  have SR:Summable (fun a:ℕ=>‖R a‖):=Summable.of_nonneg_of_le (fun a=>norm_nonneg _) (fun a=>norm_integral_le_integral_norm _) S
  have SW:Summable (fun a:ℕ=>‖W a‖):=growing_tower_summable p g (A ε) (B ε) E
  have SRW:Summable (fun a:ℕ=>‖momentTerm (Q ε) (T ε) g p 0 0 (a+1)‖):=by
    simp_rw [Y];exact Summable.of_nonneg_of_le (fun a=>norm_nonneg _) (fun a=>norm_add_le _ _) (SR.add SW)
  refine ⟨T1,SRW,?_,?_⟩
  · unfold rawMoment growingMoment residualMoment
    simp_rw [Y]
    rw [Summable.tsum_add SR.of_norm SW.of_norm]
    unfold R W;ring
  · unfold residualMoment residualMass
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm SR).trans
      (SR.tsum_le_tsum (fun a=>norm_integral_le_integral_norm _) S)) (norm_nonneg _)

theorem actual_lowest_first_residue(Q T:ℝ→ShiftedQ)(p:ℕ){g:ℝ}(G:0<g)(A B:ℝ→ℂ)(A0 B0:ℂ)
    (HA:Tendsto A (𝓝[<] 0) (𝓝 A0))(HB:Tendsto B (𝓝[<] 0) (𝓝 B0))
    {C:ℝ}(C0:0≤C)
    (H:∀ᶠ ε:ℝ in 𝓝[<] 0,
      (∀a,Integrable (firstResidual Q T p g A B ε a)) ∧
      Summable (fun a:ℕ=>∫u:ℝ,‖firstResidual Q T p g A B ε a u‖) ∧
      residualMass Q T p g A B ε≤C):
    Tendsto (fun ε:ℝ=>((-2*ε:ℝ):ℂ)*rawMoment (Q ε) (T ε) g p 0 0) (𝓝[<] 0)
      (𝓝 (-2*Complex.I*(g:ℂ)^(2*p+2)*B0)):=by
  have U:Tendsto (fun ε:ℝ=>|-2*ε| *(‖Complex.I/((g*π:ℝ):ℂ)‖*C)) (𝓝[<] 0) (𝓝 0):=by
    have F:Continuous (fun ε:ℝ=>|-2*ε| *(‖Complex.I/((g*π:ℝ):ℂ)‖*C)):=by fun_prop
    simpa using (F.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have R:Tendsto (fun ε:ℝ=>((-2*ε:ℝ):ℂ)*residualMoment Q T p g A B ε) (𝓝[<] 0) (𝓝 0):=by
    apply squeeze_zero_norm' _ U
    filter_upwards [H,self_mem_nhdsWithin] with ε L E
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((exact_subtracted_lowest Q T p g A B E L.1 L.2.1).2.2.2.trans
      (mul_le_mul_of_nonneg_left L.2.2 (norm_nonneg _))) (abs_nonneg _)
  have V:=(actual_moving_growing_residue p G A B A0 B0 HA HB).add R
  rw [add_zero] at V
  apply V.congr'
  filter_upwards [H,self_mem_nhdsWithin] with ε L E
  rw [(exact_subtracted_lowest Q T p g A B E L.1 L.2.1).2.2.1,mul_add]

#print axioms exact_subtracted_lowest
#print axioms actual_lowest_first_residue
end AdS5CFT4.Perturbative.KonishiSOv
