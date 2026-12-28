import AdS5CFT4.Gauge.KKNonAbelianAngularForms
/-! Actual S5 Hodge/contraction identity from its ambient
determinant volume. Six tangent vectors are genuinely linearly
dependent (unit Y annihilates their matrix), so no missing
orientation or dimensional factor in dω3=4 i_K ω5.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

def projection(y u:Vec):Vec:=u-(dot y u)•y
def generator(u v y:Vec):Vec:=(dot y u)•v-(dot y v)•u
theorem projection_tangent(y u:Vec)(hy:unit y):tangent y (projection y u):=by
  unfold tangent projection unit at *
  have E:dot y (u-dot y u•y)=dot y u-dot y u*dot y y:=by
    unfold dot
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [E,hy,mul_one,sub_self]
theorem decomp(y u:Vec):u=dot y u•y+projection y u:=by unfold projection;abel

theorem actual_all_tangent_det_zero(y:Vec)(w:I→Vec)(hy:unit y)(h:∀i,tangent y (w i)):det6 w=0:=by
  by_contra hd
  let M:Mat:=fun i j=>w i j
  have H:M*ᵥy=0:=by
    funext i
    change dot (w i) y=0
    rw [dot_comm]
    exact h i
  have J:=congrArg (fun z:Vec=>M⁻¹*ᵥz) H
  have K:M⁻¹*M=1:=Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)
  rw [Matrix.mulVec_mulVec,K,Matrix.one_mulVec,Matrix.mulVec_zero] at J
  rw [J] at hy
  simp [unit,dot] at hy

theorem update0(u v a b c d z:Vec):
    Function.update (![u,v,a,b,c,d]:I→Vec) 0 z=![z,v,a,b,c,d]:=by
  funext i
  fin_cases i <;> norm_num [Function.update]
theorem update1(u v a b c d z:Vec):
    Function.update (![u,v,a,b,c,d]:I→Vec) 1 z=![u,z,a,b,c,d]:=by
  funext i
  fin_cases i <;> norm_num [Function.update]

theorem det_first_add(u w v a b c d:Vec):
    det6 ![u+w,v,a,b,c,d]=det6 ![u,v,a,b,c,d]+det6 ![w,v,a,b,c,d]:=by
  rw [←update0 u v a b c d (u+w),det6_update_add,update0,update0]
theorem det_first_smul(u v a b c d:Vec)(s:ℝ):
    det6 ![s•u,v,a,b,c,d]=s*det6 ![u,v,a,b,c,d]:=by
  rw [←update0 u v a b c d (s•u),det6_update_smul,update0]
theorem det_second_add(u v w a b c d:Vec):
    det6 ![u,v+w,a,b,c,d]=det6 ![u,v,a,b,c,d]+det6 ![u,w,a,b,c,d]:=by
  rw [←update1 u v a b c d (v+w),det6_update_add,update1,update1]
theorem det_second_smul(u v a b c d:Vec)(s:ℝ):
    det6 ![u,s•v,a,b,c,d]=s*det6 ![u,v,a,b,c,d]:=by
  rw [←update1 u v a b c d (s•v),det6_update_smul,update1]
theorem det_second_sub(u v w a b c d:Vec):
    det6 ![u,v-w,a,b,c,d]=det6 ![u,v,a,b,c,d]-det6 ![u,w,a,b,c,d]:=by
  rw [sub_eq_add_neg,←neg_one_smul ℝ w,det_second_add,det_second_smul]
  ring

theorem det_repeat01(y a b c d:Vec):det6 ![y,y,a,b,c,d]=0:=
    det6_equal_row _ 0 1 (by decide) (by simp)

theorem determinant_contraction(y u v a b c d:Vec)(hy:unit y)
    (ha:tangent y a)(hb:tangent y b)(hc:tangent y c)(hd:tangent y d):
    det6 ![u,v,a,b,c,d]=omega5 y (generator u v y) a b c d:=by
  let p:=projection y u
  let q:=projection y v
  let α:=dot y u
  let β:=dot y v
  have U:u=α•y+p:=decomp y u
  have V:v=β•y+q:=decomp y v
  have Z:det6 ![p,q,a,b,c,d]=0:=by
    apply actual_all_tangent_det_zero y _ hy
    intro i
    fin_cases i
    · exact projection_tangent y u hy
    · exact projection_tangent y v hy
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have E:det6 ![y,u,a,b,c,d]=det6 ![y,p,a,b,c,d]:=by
    calc _=det6 ![y,α•y+p,a,b,c,d]:=by rw [←U]
         _=_:=by rw [det_second_add,det_second_smul,det_repeat01,mul_zero,zero_add]
  have F:det6 ![p,v,a,b,c,d]= -β*det6 ![y,u,a,b,c,d]:=by
    calc _=det6 ![p,β•y+q,a,b,c,d]:=by rw [←V]
         _=β*det6 ![p,y,a,b,c,d]+det6 ![p,q,a,b,c,d]:=by rw [det_second_add,det_second_smul]
         _=_:=by rw [Z,swap01 y p a b c d,←E];ring
  calc _=det6 ![α•y+p,v,a,b,c,d]:=by rw [←U]
       _=α*det6 ![y,v,a,b,c,d]+det6 ![p,v,a,b,c,d]:=by rw [det_first_add,det_first_smul]
       _=omega5 y (generator u v y) a b c d:=by
          rw [F]
          unfold omega5 generator
          rw [det_second_sub,det_second_smul,det_second_smul]
          dsimp [α,β]
          ring

theorem actual_dOmega3_Hodge(y u v a b c d:Vec)(hy:unit y)
    (ha:tangent y a)(hb:tangent y b)(hc:tangent y c)(hd:tangent y d):
    dOmega3 u v y a b c d=4*omega5 y (generator u v y) a b c d:=by
  rw [actual_dOmega3,determinant_contraction y u v a b c d hy ha hb hc hd]
#print axioms actual_all_tangent_det_zero
#print axioms determinant_contraction
#print axioms actual_dOmega3_Hodge
end AdS5CFT4.Gauge.KKNonAbelian
