import AdS5CFT4.Perturbative.QSCSmallSpinEvenGluing
/-! Actual asymptotic charge readout for twist two at every
fixed positive coupling. All limits are taken on the original
positive exterior Zhukovsky sheet, not weak-g Taylor terms. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex Filter Set
open scoped Topology

theorem inv_real_atTop:Tendsto (fun x:ℝ=>(x:ℂ)⁻¹) atTop (𝓝 0):=by
  have H:=Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_inv] using H

theorem physicalU_ratio(g:ℝ):
    Tendsto (fun x:ℝ=>uniformU g (x:ℂ)/(x:ℂ)) atTop (𝓝 (g:ℂ)):=by
  have H:Tendsto (fun x:ℝ=>(g:ℂ)*(1+((x:ℂ)⁻¹)^2)) atTop (𝓝 (g:ℂ)):=by
    simpa using ((inv_real_atTop.pow 2).const_add 1).const_mul (g:ℂ)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  have Z:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr X.ne'
  unfold uniformU
  field_simp [Z]

theorem twistTwo_Pone_asym(g:ℝ)(ε:ℂ):
    Tendsto (fun x:ℝ=>uniformU g (x:ℂ)*Pone 1 ε (x:ℂ)) atTop (𝓝 (ε*(g:ℂ))):=by
  apply ((physicalU_ratio g).const_mul ε).congr
  intro x
  unfold Pone
  rw [pow_one,div_eq_mul_inv]
  ring

theorem twistTwo_Ptwo_asym(g:ℝ)(ε:ℂ)(G:0<g):
    Tendsto (fun x:ℝ=>(uniformU g (x:ℂ))^2*Ptwo (2*Real.pi*g) 1 ε (x:ℂ)) atTop
      (𝓝 (-ε*(g:ℂ)^2*Icoeff (2*Real.pi*g) 3)):=by
  have C:0<2*Real.pi*g:=by positivity
  have A:=((physicalU_ratio g).pow 2).const_mul (-ε)
  have B: Tendsto (fun x:ℝ=>tailRegular (2*Real.pi*g) 1 ((x:ℂ)⁻¹)) atTop
      (𝓝 (Icoeff (2*Real.pi*g) 3)):=by
    exact (tail_atZero (2*Real.pi*g) 1 C).comp inv_real_atTop
  apply (A.mul B).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  have Z:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr X.ne'
  unfold Ptwo
  rw [oddTail_factored]
  simp only [pow_one,show 2*1+1=3 by decide]
  field_simp [Z]

theorem twistTwo_Pthree_asym(g:ℝ)(ε:ℂ)(G:0<g):
    Tendsto (fun x:ℝ=>Pthree 1 ε (x:ℂ)/uniformU g (x:ℂ)) atTop (𝓝 (-ε/(g:ℂ))):=by
  have C:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  have A:Tendsto (fun x:ℝ=>ε*(((x:ℂ)⁻¹)^2-1)) atTop (𝓝 (-ε)):=by
    simpa using ((inv_real_atTop.pow 2).sub_const 1).const_mul ε
  apply (A.div (physicalU_ratio g) C).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  have Z:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr X.ne'
  unfold Pthree
  simp only [Pi.div_apply,pow_one]
  rw [show ε*(((x:ℂ)⁻¹)^2-1)=(ε*((x:ℂ)⁻¹-(x:ℂ)))/(x:ℂ) by field_simp [Z],
    div_div_div_cancel_right₀ Z]

theorem twistTwo_Pfour_asym(g:ℝ)(ε:ℂ)(G:0<g):
    Tendsto (fun x:ℝ=>Pfour (2*Real.pi*g) 1 ε (x:ℂ)) atTop
      (𝓝 (-ε*Icoeff (2*Real.pi*g) 1)):=by
  have C:0<2*Real.pi*g:=by positivity
  have A:Tendsto (fun x:ℝ=>ε*(1-((x:ℂ)⁻¹)^2)) atTop (𝓝 ε):=by
    simpa using ((inv_real_atTop.pow 2).const_sub 1).const_mul ε
  have B: Tendsto (fun x:ℝ=>tailRegular (2*Real.pi*g) 0 ((x:ℂ)⁻¹)) atTop
      (𝓝 (Icoeff (2*Real.pi*g) 1)):=by
    exact (tail_atZero (2*Real.pi*g) 0 C).comp inv_real_atTop
  have T:=((A.mul B).sub_const (2*ε*Icoeff (2*Real.pi*g) 1))
  have E:ε*Icoeff (2*Real.pi*g) 1-2*ε*Icoeff (2*Real.pi*g) 1= -ε*Icoeff (2*Real.pi*g) 1:=by ring
  rw [E] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  have Z:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr X.ne'
  rw [twist_two_source _ _ _ Z]
  have H:oddPlus (2*Real.pi*g) ((x:ℂ)⁻¹)=oddTail (2*Real.pi*g) 0 ((x:ℂ)⁻¹):=by
    simp [oddPlus,oddTail]
  unfold oddMinus
  rw [H,oddTail_factored]
  simp only [Nat.mul_zero,Nat.zero_add,pow_one]
  have K:((x:ℂ)-(x:ℂ)⁻¹)*(x:ℂ)⁻¹=1-((x:ℂ)⁻¹)^2:=by
    rw [sub_mul,mul_inv_cancel₀ Z]
    ring
  change ε*(1-((x:ℂ)⁻¹)^2)*tailRegular (2*Real.pi*g) 0 ((x:ℂ)⁻¹)-2*ε*Icoeff (2*Real.pi*g) 1 =
    ε*((x:ℂ)-(x:ℂ)⁻¹)*((x:ℂ)⁻¹*tailRegular (2*Real.pi*g) 0 ((x:ℂ)⁻¹))-2*ε*Icoeff (2*Real.pi*g) 1
  rw [show ε*((x:ℂ)-(x:ℂ)⁻¹)*((x:ℂ)⁻¹*tailRegular (2*Real.pi*g) 0 ((x:ℂ)⁻¹))=
    ε*(((x:ℂ)-(x:ℂ)⁻¹)*(x:ℂ)⁻¹)*tailRegular (2*Real.pi*g) 0 ((x:ℂ)⁻¹) by ring,K]

#print axioms twistTwo_Pone_asym
#print axioms twistTwo_Ptwo_asym
#print axioms twistTwo_Pthree_asym
#print axioms twistTwo_Pfour_asym
end AdS5CFT4.Perturbative.QSC.SmallSpin
