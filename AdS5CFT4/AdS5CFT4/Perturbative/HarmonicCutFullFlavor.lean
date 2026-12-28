import AdS5CFT4.Perturbative.HarmonicCutSupercharge
/-! # Recovery of the two-occupied Grassmann sector of the actual MHV cut.
The three previously checked occupancy sectors are complemented by the
independent two-letter product and its determinant. This completes each
physical fermion-flavor Fock factor without assuming independent matrix
elements or replacing the Grassmann algebra by commuting variables. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HarmonicCut.MHV
open Complex Matrix AdS5CFT4.SUSY AdS5CFT4.SUSY.Ward
set_option backward.isDefEq.respectTransparency false
abbrev fι (v:V):A:=ExteriorAlgebra.ι ℂ v
theorem antiswap (x y:V):fι x*fι y= -(fι y*fι x):=eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ..)
theorem replace_first (θ:ℝ) (a:Fin 4):kernel θ a*fι (η 0 a)=kernel θ a*fι (out1 θ a):=by
  have C:kernel θ a*fι (lead θ a)=0:=by
    unfold kernel;rw [mul_assoc,antiswap (tail θ a) (lead θ a),mul_neg,←mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul,neg_zero]
  dsimp only [fι] at C;rw [shift_first,map_sub,mul_sub,sub_eq_zero] at C;exact C
theorem replace_second (θ:ℝ) (a:Fin 4):kernel θ a*fι (η 1 a)=kernel θ a*fι (out2 θ a):=by
  have C:kernel θ a*fι (tail θ a)=0:=by
    unfold kernel;rw [mul_assoc,ExteriorAlgebra.ι_sq_zero,mul_zero]
  dsimp only [fι] at C;rw [shift_second,map_sub,mul_sub,sub_eq_zero] at C;exact C
theorem cut_both (θ:ℝ) (a:Fin 4):
    read a (kernel θ a*(fι (η 0 a)*fι (η 1 a)))=fι (out1 θ a)*fι (out2 θ a):=by
  have H:kernel θ a*(fι (η 0 a)*fι (η 1 a))=kernel θ a*(fι (out1 θ a)*fι (out2 θ a)):=by
    rw [←mul_assoc,replace_first,mul_assoc,antiswap (out1 θ a) (η 1 a),mul_neg,←mul_assoc,
      replace_second,mul_assoc,antiswap (out2 θ a) (out1 θ a),mul_neg,neg_neg]
  rw [H]
  apply kernel_read <;>unfold contract <;>rw [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι] <;>simp [out1,out2,η]
theorem rotation_top (θ:ℝ) (a:Fin 4):
    fι (out1 θ a)*fι (out2 θ a)=fι (η 2 a)*fι (η 3 a):=by
  let u:Weyl:=![-(Real.sin θ:ℂ),-(Real.cos θ:ℂ)]
  let v:Weyl:=![(Real.cos θ:ℂ),-(Real.sin θ:ℂ)]
  have H:=pair_wedge u v (η 2 a) (η 3 a)
  have K:bracket (fun α=>![u 0,u 1] α) (fun α=>![v 0,v 1] α)=1:=by
    have D:(Real.sin θ:ℂ)^2+(Real.cos θ:ℂ)^2=1:=by exact_mod_cast Real.sin_sq_add_cos_sq θ
    simp [u,v,bracket];simp only [←Complex.ofReal_sin,←Complex.ofReal_cos];linear_combination D
  rw [K,one_smul] at H
  simpa [u,v,out1,out2,sub_eq_add_neg,neg_smul] using H
theorem two_occupied (θ:ℝ) (a:Fin 4):
    read a (kernel θ a*(fι (η 0 a)*fι (η 1 a)))=fι (η 2 a)*fι (η 3 a):=by
  rw [cut_both,rotation_top]
end AdS5CFT4.Perturbative.HarmonicCut.MHV
#print axioms AdS5CFT4.Perturbative.HarmonicCut.MHV.two_occupied
