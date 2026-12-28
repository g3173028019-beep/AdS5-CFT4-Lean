import AdS5CFT4.Gauge.KKNonAbelianEq4
/-! Ambient determinant polarization underlying the actual
four-horizontal/two-vertical magnetic Bianchi component.
Both skew generators are arbitrary; no commuting Cartan ansatz.
A unit Y and two tangent arguments let the four remaining
vectors split into their Y components. All-tangent determinant
vanishes by the actual six-dimensional tangent dependency.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

theorem update3(u v r s a b z:Vec):
    Function.update (![u,v,r,s,a,b]:I→Vec) 3 z=![u,v,r,z,a,b]:=by
  funext i
  fin_cases i <;> norm_num [Function.update]

theorem det_third_add(u v r t s a b:Vec):
    det6 ![u,v,r+t,s,a,b]=det6 ![u,v,r,s,a,b]+det6 ![u,v,t,s,a,b]:=by
  rw [←update2 u v r s a b (r+t),det6_update_add,update2,update2]
theorem det_third_smul(u v r s a b:Vec)(γ:ℝ):
    det6 ![u,v,γ•r,s,a,b]=γ*det6 ![u,v,r,s,a,b]:=by
  rw [←update2 u v r s a b (γ•r),det6_update_smul,update2]
theorem det_fourth_add(u v r s t a b:Vec):
    det6 ![u,v,r,s+t,a,b]=det6 ![u,v,r,s,a,b]+det6 ![u,v,r,t,a,b]:=by
  rw [←update3 u v r s a b (s+t),det6_update_add,update3,update3]
theorem det_fourth_smul(u v r s a b:Vec)(γ:ℝ):
    det6 ![u,v,r,γ•s,a,b]=γ*det6 ![u,v,r,s,a,b]:=by
  rw [←update3 u v r s a b (γ•s),det6_update_smul,update3]
theorem det_fourth_sub(u v r s t a b:Vec):
    det6 ![u,v,r,s-t,a,b]=det6 ![u,v,r,s,a,b]-det6 ![u,v,r,t,a,b]:=by
  rw [sub_eq_add_neg,←neg_one_smul ℝ t,det_fourth_add,det_fourth_smul]
  ring

theorem det_repeat23(u v y a b:Vec):det6 ![u,v,y,y,a,b]=0:=det6_equal_row _ 2 3 (by decide) (by simp)
theorem det_repeat02(y v s a b:Vec):det6 ![y,v,y,s,a,b]=0:=det6_equal_row _ 0 2 (by decide) (by simp)
theorem det_repeat03(y v r a b:Vec):det6 ![y,v,r,y,a,b]=0:=det6_equal_row _ 0 3 (by decide) (by simp)

theorem pair_swap(u v r s a b:Vec):
    det6 ![u,v,r,s,a,b]=det6 ![r,s,u,v,a,b]:=by
  have E1:=swap12 u v r s a b
  have E2:=swap01 u r v s a b
  have E3:=swap23 r u v s a b
  have E4:=swap12 r u s v a b
  -- E4 uses swap of the second and third row of [r,u,s,v].
  linarith

theorem det_projection_third(y k r s a b:Vec):
    det6 ![y,k,projection y r,s,a,b]=det6 ![y,k,r,s,a,b]:=by
  have E:r=dot y r•y+projection y r:=decomp y r
  have H:det6 ![y,k,r,s,a,b]=det6 ![y,k,dot y r•y+projection y r,s,a,b]:=by rw [←E]
  rw [det_third_add,det_third_smul,det_repeat02,mul_zero,zero_add] at H
  exact H.symm
theorem det_projection_fourth(y k r s a b:Vec):
    det6 ![y,k,r,projection y s,a,b]=det6 ![y,k,r,s,a,b]:=by
  have E:s=dot y s•y+projection y s:=decomp y s
  have H:det6 ![y,k,r,s,a,b]=det6 ![y,k,r,dot y s•y+projection y s,a,b]:=by rw [←E]
  rw [det_fourth_add,det_fourth_smul,det_repeat03,mul_zero,zero_add] at H
  exact H.symm
theorem det_projection_after_y(u v y r a b:Vec):
    det6 ![u,v,y,projection y r,a,b]=det6 ![u,v,y,r,a,b]:=by
  have E:r=dot y r•y+projection y r:=decomp y r
  have H:det6 ![u,v,y,r,a,b]=det6 ![u,v,y,dot y r•y+projection y r,a,b]:=by rw [←E]
  rw [det_fourth_add,det_fourth_smul,det_repeat23,mul_zero,zero_add] at H
  exact H.symm

theorem actual_pfaffian_det_split(y u v r s a b:Vec)(hy:unit y)(ha:tangent y a)(hb:tangent y b):
    det6 ![u,v,r,s,a,b]=omega3 u v y (generator r s y) a b+
      omega3 r s y (generator u v y) a b:=by
  have R:r=dot y r•y+projection y r:=decomp y r
  have S:s=dot y s•y+projection y s:=decomp y s
  have H:det6 ![u,v,r,s,a,b]=dot y r*det6 ![u,v,y,s,a,b]+det6 ![u,v,projection y r,s,a,b]:=by
    calc _=det6 ![u,v,dot y r•y+projection y r,s,a,b]:=by rw [←R]
         _=_:=by rw [det_third_add,det_third_smul]
  have J:det6 ![u,v,projection y r,s,a,b]=
      dot y s*det6 ![u,v,projection y r,y,a,b]+det6 ![u,v,projection y r,projection y s,a,b]:=by
    calc _=det6 ![u,v,projection y r,dot y s•y+projection y s,a,b]:=by rw [←S]
         _=_:=by rw [det_fourth_add,det_fourth_smul]
  have K:det6 ![u,v,projection y r,projection y s,a,b]=omega3 r s y (generator u v y) a b:=by
    rw [determinant_contraction y u v _ _ a b hy (projection_tangent y r hy)
      (projection_tangent y s hy) ha hb]
    unfold omega5 omega3
    rw [det_projection_third,det_projection_fourth,pair_swap]
  rw [H,J,K,swap23 u v y (projection y r) a b,det_projection_after_y]
  unfold omega3 generator
  rw [det_fourth_sub u v y (dot y r•s) (dot y s•r) a b,
    det_fourth_smul u v y s a b (dot y r),det_fourth_smul u v y r a b (dot y s)]
  ring
#print axioms actual_pfaffian_det_split
end AdS5CFT4.Gauge.KKNonAbelian
