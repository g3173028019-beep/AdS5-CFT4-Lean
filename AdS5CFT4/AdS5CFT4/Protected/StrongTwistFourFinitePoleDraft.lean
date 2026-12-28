import AdS5CFT4.Protected.StrongTwistFourFiniteBarnes

/-! Pending: deterministic elab timeout in gammaReg derivative, not checked. -/
noncomputable section
namespace AdS5CFT4.Protected.StrongTwistFourFinite
open Filter
open scoped Topology
lemma reg_jet:HasDerivAt gammaReg 0 0:=by
 let d:=deriv Real.Gamma (1:ℝ)
 have G:HasDerivAt Real.Gamma d 1:=(Real.differentiableAt_Gamma (s:=1) (by intro n;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n])).hasDerivAt
 let J:=hasDerivAt_id (0:ℝ)
 have Gminus:HasDerivAt (fun w:ℝ=>Real.Gamma (1-w)) (-d) 0:=by
  have H:HasDerivAt Real.Gamma d (1-(0:ℝ)):=by simpa using G
  simpa [Function.comp_def,id_eq] using H.comp 0 (J.const_sub 1)
 have Gplus:HasDerivAt (fun w:ℝ=>Real.Gamma (1+w)) d 0:=by
  have H:HasDerivAt Real.Gamma d (1+(0:ℝ)):=by simpa using G
  simpa [Function.comp_def,id_eq] using H.comp 0 (J.const_add 1)
 have G₂:HasDerivAt (fun w:ℝ=>Real.Gamma (1-2*w)) (-2*d) 0:=by
  have H:HasDerivAt Real.Gamma d (1-2*(0:ℝ)):=by simpa using G
  convert H.comp 0 ((J.const_mul 2).const_sub 1) using 1 <;> simp [Function.comp_def,id_eq] <;> ring
 have M4:HasDerivAt ((fun w:ℝ=>Real.Gamma (1-w))^4) (-4*d) 0:=by
  apply (Gminus.pow 4).congr_deriv
  norm_num [Real.Gamma_one] <;> ring
 have P2:HasDerivAt ((fun w:ℝ=>Real.Gamma (1+w))^2) (2*d) 0:=by
  apply (Gplus.pow 2).congr_deriv
  norm_num [Real.Gamma_one] <;> ring
 have N:Real.Gamma (1-2*(0:ℝ))≠0:=by norm_num [Real.Gamma_one]
 have T:HasDerivAt (((fun w:ℝ=>Real.Gamma (1-w))^4)*((fun w:ℝ=>Real.Gamma (1+w))^2)/(fun w:ℝ=>Real.Gamma (1-2*w))) 0 0:=by
  apply ((M4.mul P2).div G₂ N).congr_deriv
  norm_num [Real.Gamma_one,Pi.mul_apply,Pi.pow_apply] <;> ring
 exact T

lemma pole_jet:HasDerivAt poleReg (-1/150) 0:=by
 have H:HasDerivAt (fun w=>rat w*gammaReg w) (-1/150) 0:=by
  have T:=rat_jet.mul reg_jet
  rw [rat_zero,reg_zero] at T
  convert T using 1 <;> norm_num
 apply H.congr_of_eventuallyEq
 filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (show |(0:ℝ)|<1/4 by norm_num))] with w W
 exact actual_gamma_shift W

lemma pole_zero:poleReg 0=1/40:=by rw [actual_gamma_shift (by norm_num:|(0:ℝ)|<1/4),rat_zero,reg_zero,mul_one]

theorem actual_finite_pole (L:ℝ):
 Tendsto (fun w:ℝ=>(w^2*Real.Gamma w^2*value w*Real.exp (-L*w)-1/40)/w)
 (𝓝[≠] 0) (𝓝 (-1/150-L/40)):=by
 have E:HasDerivAt (fun w:ℝ=>Real.exp (-L*w)) (-L) 0:=by simpa using ((hasDerivAt_id (0:ℝ)).const_mul (-L)).exp
 have H:HasDerivAt (fun w=>poleReg w*Real.exp (-L*w)) (-1/150-L/40) 0:=by
  convert pole_jet.mul E using 1 <;> simp [pole_zero] <;> ring
 apply H.tendsto_slope.congr'
 filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ)] with w W
 have W₀:w≠0:=by simpa using W
 have A:Real.Gamma (1+w)=w*Real.Gamma w:=by rw [add_comm,Real.Gamma_add_one W₀]
 simp only [slope_def_field,sub_zero,mul_zero,Real.exp_zero,mul_one,pole_zero]
 rw [poleReg,A]
 ring

#print axioms actual_family
#print axioms pole_jet
#print axioms actual_finite_pole
end AdS5CFT4.Protected.StrongTwistFourFinite
