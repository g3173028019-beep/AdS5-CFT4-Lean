import AdS5CFT4.Perturbative.S4MirrorActualPartialIntegral
import AdS5CFT4.Perturbative.MirrorPoleFourthUniqueness
import AdS5CFT4.Perturbative.S4MirrorKinematicJet
/-! The actual upper central coefficient in the independently existing
partial fraction expansion is precisely the already measured fourth
Laurent jet i a3(Q). Match the literal rational functions on a
punctured neighborhood and prove coefficient uniqueness with true
continuous regular remainders. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Filter Set Polynomial Finset
open scoped Topology
open AdS5CFT4.Perturbative.MirrorPolePeriod
set_option backward.isDefEq.respectTransparency false

theorem center_mem(Q:ℝ):Complex.I*(Q:ℂ)∈poleSites Q:=by
  unfold poleSites
  apply mem_image.mpr
  exact ⟨Sum.inl 0,mem_univ _,by simp [poleSite,centerSite]⟩
theorem center_order(Q:ℝ):poleOrder Q (Complex.I*(Q:ℂ))=4:=by simp [poleOrder]

theorem continuous_shift (f:ℂ→ℂ)(p:ℂ)(C:ContinuousAt f p):
    ContinuousAt (fun w:ℂ=>f (p+w)) 0:=by
  have E:ContinuousAt (fun w:ℂ=>p+w) 0:=continuousAt_const.add continuousAt_id
  exact C.comp_of_eq E (add_zero p)

theorem central_partial_coefficient {Q:ℝ}(H:1<Q)
    (c:(p:ℂ)→Fin (poleOrder Q p)→ℂ)(F:PhysicalExpansion Q c):
    firstCoefficient (poleOrder Q) c (Complex.I*(Q:ℂ))=Complex.I*a3 (Q:ℂ):=by
  let p:=Complex.I*(Q:ℂ)
  have P:p∈poleSites Q:=center_mem Q
  have N:poleOrder Q p=4:=center_order Q
  obtain ⟨U,UH⟩:=q_principal_part (show 0<Q by linarith)
  let A:ℂ→ℂ:=fun w=>U.eval (-Complex.I*w)/(denominator (Q:ℂ)).eval (-Complex.I*w)
  let B:ℂ→ℂ:=fun w=>regularPart (poleSites Q) (poleOrder Q) c p (p+w)
  have DN:d0 (Q:ℂ)≠0:=d0_real_ne (show Q≠0 by linarith)
  have DC:Continuous (fun w:ℂ=>(denominator (Q:ℂ)).eval (-Complex.I*w)):=
    (denominator (Q:ℂ)).continuous.comp (by fun_prop)
  have D0:(denominator (Q:ℂ)).eval (-Complex.I*(0:ℂ))≠0:=by rw [mul_zero,denominator_zero];exact DN
  have AC:ContinuousAt A 0:=by
    unfold A
    exact (U.continuous.comp (show Continuous (fun w:ℂ=> -Complex.I*w) by fun_prop)).continuousAt.div DC.continuousAt D0
  have BC:ContinuousAt B 0:=
    continuous_shift (regularPart (poleSites Q) (poleOrder Q) c p) p
      (regularPart_cont (poleSites Q) (poleOrder Q) c p)
  have T:Tendsto (fun w:ℂ=>p+w) (𝓝[≠] (0:ℂ)) (𝓝[≠] p):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have X:Tendsto (fun w:ℂ=>p+w) (𝓝[≠] (0:ℂ)) (𝓝 (p+0)):=
        (continuousAt_const.add continuousAt_id : ContinuousAt (fun w:ℂ=>p+w) 0).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [add_zero] using X
    · filter_upwards [self_mem_nhdsWithin] with w W
      change p+w≠p
      intro E
      have Wn:w≠0:=W
      apply Wn
      linear_combination E
  have L:=T.eventually (local_part (poleSites Q) (poleOrder Q) (physicalNumerator Q) c F P)
  let c0:=c p ⟨0,by omega⟩
  let c1:=c p ⟨1,by omega⟩
  let c2:=c p ⟨2,by omega⟩
  let c3:=c p ⟨3,by omega⟩
  have E:∀ᶠ w:ℂ in 𝓝[≠] (0:ℂ),(c0-a0 (Q:ℂ)*Complex.I^4)+(c1-a1 (Q:ℂ)*Complex.I^3)*w+
      (c2-a2 (Q:ℂ)*Complex.I^2)*w^2+(c3-Complex.I*a3 (Q:ℂ))*w^3=w^4*(A w-B w):=by
    filter_upwards [L,(DC.continuousAt.eventually_ne D0).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w W D W0
    have Wn:w≠0:=W0
    change (physicalNumerator Q).eval (p+w)/(poleDen (poleSites Q) (poleOrder Q)).eval (p+w)=
       (∑j:Fin (poleOrder Q p),c p j/(p+w-p)^(poleOrder Q p-j.val))+B w at W
    rw [←literal_kernel_ratio H,add_sub_cancel_left,four_sum N] at W
    have J:=UH w Wn D
    change rationalKernel (Q:ℂ) (p+w)=a0 (Q:ℂ)*Complex.I^4/w^4+a1 (Q:ℂ)*Complex.I^3/w^3+
      a2 (Q:ℂ)*Complex.I^2/w^2+Complex.I*a3 (Q:ℂ)/w+A w at J
    rw [J] at W
    change _/w^4+_/w^3+_/w^2+_/w+A w=c0/w^4+c1/w^3+c2/w^2+c3/w+B w at W
    field_simp [Wn] at W
    linear_combination -W
  have U0:=fourth_coeff_unique _ _ _ _ (fun w=>A w-B w) (AC.sub BC) E
  rw [firstCoeff_four _ _ N]
  change c3=Complex.I*a3 (Q:ℂ)
  exact sub_eq_zero.mp U0.2.2.2
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.central_partial_coefficient
