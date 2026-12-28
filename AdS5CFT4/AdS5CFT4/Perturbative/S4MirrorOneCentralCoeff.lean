import AdS5CFT4.Perturbative.S4MirrorOneActualRational
import AdS5CFT4.Perturbative.S4MirrorActualCentralCoeff
/-! Exceptional physical Q=1 central Laurent readout. The filled
oneKernel equals the original rationalKernel in a genuine punctured
neighborhood of i; its newly constructed partial fraction coefficient
there is the independently computed i a3(1). -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Filter Set Polynomial Finset
open scoped Topology
open AdS5CFT4.Perturbative.MirrorPolePeriod
set_option backward.isDefEq.respectTransparency false

theorem one_center_mem:Complex.I∈oneSites:=by
  apply mem_image.mpr
  exact ⟨Sum.inl 0,mem_univ _,by simp [oneSite,centerSite]⟩
theorem one_center_order:oneOrders Complex.I=4:=by simp [oneOrders,poleOrder]
theorem one_rational_near_center:
    ∀ᶠ w:ℂ in 𝓝[≠] (0:ℂ),rationalKernel 1 (Complex.I+w)=oneKernel (Complex.I+w):=by
  let u:ℂ→ℂ:=fun w=>(Complex.I+w)/2
  have UC:Continuous u:=by unfold u;fun_prop
  have PC:Continuous P:=by unfold P;fun_prop
  have C:Continuous (fun w:ℂ=>2*Complex.I+w):=by fun_prop
  have C0:(2*Complex.I+(0:ℂ))≠0:=by simp [Complex.I_ne_zero]
  have U0:P (u 0)≠0:=by unfold u;rw [add_zero,P_plus];norm_num
  have V0:P (u 0+Complex.I)≠0:=by unfold u;apply P_ne;norm_num [Complex.div_im]
  have W0:P (u 0-Complex.I)≠0:=by unfold u;apply P_ne;norm_num [Complex.div_im]
  have A:Continuous (fun w:ℂ=>P (u w+Complex.I)):=PC.comp (UC.add continuous_const)
  have B:Continuous (fun w:ℂ=>P (u w-Complex.I)):=PC.comp (UC.sub continuous_const)
  filter_upwards [(C.continuousAt.eventually_ne C0).filter_mono nhdsWithin_le_nhds,
    ((PC.comp UC).continuousAt.eventually_ne U0).filter_mono nhdsWithin_le_nhds,
    (A.continuousAt.eventually_ne V0).filter_mono nhdsWithin_le_nhds,
    (B.continuousAt.eventually_ne W0).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w C1 X Y Z W
  have N:w≠0:=W
  apply one_cancel
  · rw [show D 1 (Complex.I+w)=w*(2*Complex.I+w) by unfold D;ring_nf;rw [Complex.I_sq];ring]
    exact mul_ne_zero N C1
  · exact X
  · exact Y
  · exact Z
theorem one_central_coefficient
    (c:(p:ℂ)→Fin (oneOrders p)→ℂ)(F:OneExpansion c):
    firstCoefficient oneOrders c Complex.I=Complex.I*a3 1:=by
  let p:=Complex.I
  have P:p∈oneSites:=one_center_mem
  have N:oneOrders p=4:=one_center_order
  obtain ⟨U,UH⟩:=q_principal_part (Q:=1) (by norm_num)
  simp only [Complex.ofReal_one,mul_one] at UH
  let A:ℂ→ℂ:=fun w=>U.eval (-Complex.I*w)/(denominator (1:ℂ)).eval (-Complex.I*w)
  let B:ℂ→ℂ:=fun w=>regularPart oneSites oneOrders c p (p+w)
  have DN:d0 (1:ℂ)≠0:=d0_real_ne (by norm_num: (1:ℝ)≠0)
  have DC:Continuous (fun w:ℂ=>(denominator (1:ℂ)).eval (-Complex.I*w)):=
    (denominator (1:ℂ)).continuous.comp (by fun_prop)
  have D0:(denominator (1:ℂ)).eval (-Complex.I*(0:ℂ))≠0:=by rw [mul_zero,denominator_zero];exact DN
  have AC:ContinuousAt A 0:=by
    unfold A
    exact (U.continuous.comp (show Continuous (fun w:ℂ=> -Complex.I*w) by fun_prop)).continuousAt.div DC.continuousAt D0
  have BC:ContinuousAt B 0:=
    continuous_shift (regularPart oneSites oneOrders c p) p
      (regularPart_cont oneSites oneOrders c p)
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
  have L:=T.eventually (local_part oneSites oneOrders oneNum c F P)
  let c0:=c p ⟨0,by omega⟩
  let c1:=c p ⟨1,by omega⟩
  let c2:=c p ⟨2,by omega⟩
  let c3:=c p ⟨3,by omega⟩
  have E:∀ᶠ w:ℂ in 𝓝[≠] (0:ℂ),(c0-a0 (1:ℂ)*Complex.I^4)+(c1-a1 (1:ℂ)*Complex.I^3)*w+
      (c2-a2 (1:ℂ)*Complex.I^2)*w^2+(c3-Complex.I*a3 (1:ℂ))*w^3=w^4*(A w-B w):=by
    filter_upwards [L,(DC.continuousAt.eventually_ne D0).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin,one_rational_near_center] with w W D W0 O
    have Wn:w≠0:=W0
    change oneNum.eval (p+w)/(poleDen oneSites oneOrders).eval (p+w)=
       (∑j:Fin (oneOrders p),c p j/(p+w-p)^(oneOrders p-j.val))+B w at W
    rw [←one_ratio,add_sub_cancel_left,four_sum N,←O] at W
    rw [UH w Wn D] at W
    rw [show U.eval (-Complex.I*w)/(denominator (1:ℂ)).eval (-Complex.I*w)=A w by rfl] at W
    change _/w^4+_/w^3+_/w^2+_/w+A w=c0/w^4+c1/w^3+c2/w^2+c3/w+B w at W
    field_simp [Wn] at W
    linear_combination -W
  have U0:=fourth_coeff_unique _ _ _ _ (fun w=>A w-B w) (AC.sub BC) E
  rw [firstCoeff_four _ _ N]
  change c3=Complex.I*a3 (1:ℂ)
  exact sub_eq_zero.mp U0.2.2.2
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.one_central_coefficient
