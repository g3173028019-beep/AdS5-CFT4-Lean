import AdS5CFT4.SUSY.N4TwoLoopMeasuredCasimir
/-! Chiral SO6 flavour contractions needed by the matrix one-loop
Yukawa beta function. These are genuinely six real physical
scalar axes, not six complex Weyl matrices counted twice. -/
noncomputable section
namespace AdS5CFT4.SUSY.TwoLoop
open Matrix BigOperators AdS5CFT4.SUSY.Scalar
open scoped Matrix

lemma axis_inner(s t:SixAxis):metric (actualAxis s) (actualAxis t)=if s=t then 1 else 0:=by
 cases s with
 | inl i=>cases t with
  | inl j=>fin_cases i <;>fin_cases j <;>norm_num [metric,actualAxis,Fin.sum_univ_three]
  | inr j=>fin_cases i <;>fin_cases j <;>norm_num [metric,actualAxis,Fin.sum_univ_three,Complex.mul_re]
 | inr i=>cases t with
  | inl j=>fin_cases i <;>fin_cases j <;>norm_num [metric,actualAxis,Fin.sum_univ_three,Complex.mul_re]
  | inr j=>fin_cases i <;>fin_cases j <;>norm_num [metric,actualAxis,Fin.sum_univ_three,Complex.mul_re]
theorem rho_inner_clifford(s t:SixAxis):
 rho s*(rho t)ᴴ+rho t*(rho s)ᴴ=(if s=t then (2:ℂ) else 0) • (1:FourByFour):=by
 unfold rho
 rw [yukawa_clifford,axis_inner]
 split <;>norm_num
lemma rho_unit_reverse(s:SixAxis):(rho s)ᴴ*rho s=1:=by
 exact Matrix.mem_unitaryGroup_iff'.mp (pack_unitary (actualAxis s) (axis_unit s))
lemma rho_sandwich(s t:SixAxis):
 rho t*(rho s)ᴴ*rho t=(if t=s then (2:ℂ) else 0) • rho t-rho s:=by
 calc
  _=(rho t*(rho s)ᴴ+rho s*(rho t)ᴴ)*rho t-rho s:=by
   rw [add_mul,Matrix.mul_assoc (rho s),rho_unit_reverse,mul_one]
   abel
  _=_:=by rw [rho_inner_clifford,Matrix.smul_mul,Matrix.one_mul]
theorem rho_sum_sandwich(s:SixAxis):
 (∑t:SixAxis,rho t*(rho s)ᴴ*rho t)=(-4:ℂ) • rho s:=by
 simp_rw [rho_sandwich,Finset.sum_sub_distrib]
 have H:(∑t:SixAxis,(if t=s then (2:ℂ) else 0) • rho t)=(2:ℂ) • rho s:=by
  simp [ite_smul]
 rw [H,Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin]
 module
theorem actual_rho_scalar_gram(s t:SixAxis):
 (rho s*(rho t)ᴴ).trace+(rho t*(rho s)ᴴ).trace=(if s=t then (8:ℂ) else 0):=by
 rw [←Matrix.trace_add,rho_inner_clifford,Matrix.trace_smul,Matrix.trace_one]
 split <;>norm_num
#print axioms axis_inner
#print axioms rho_sum_sandwich
#print axioms actual_rho_scalar_gram
end AdS5CFT4.SUSY.TwoLoop
