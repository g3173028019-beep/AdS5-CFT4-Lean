import AdS5CFT4.SUSY.SchurGiantProjectionAlgebra
import AdS5CFT4.SUSY.TwistSpatialRotor

/-! Coordinate-independent pure-spinor seed for Mikhailov's
holomorphic S5 giant (hep-th/0010206, §2.2). The same actual
ambient Spin(6) singlet satisfies Γ(Jv)ε=i Γ(v)ε for *every*
ambient vector, not only the three coordinate-plane axes.
Consequently any complex unit normal gives the same BPS
bivector eigenvalue. This is a local algebraic seed condition,
not existence of arbitrary global holomorphic cycles. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.HolomorphicGiant
open SphereSpin SpatialTwist

def Jv(v:SV):SV:=![-v 1,v 0,-v 3,v 2,-v 5,v 4]
def singlet:V4:=basis true true
def seed8:Spin6→ℂ:=liftSeed singlet

lemma lower_even_zero(A:Mat6)(h:SphereSpin.even A)(i j:SchurKK.Spin):A (Sum.inr i) (Sum.inl j)=0:=by
 have E:=congrFun (congrFun h (Sum.inr i)) (Sum.inl j)
 simp [χ,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,ite_mul,mul_ite] at E
 linear_combination E/(-2)
lemma even_seed(A:Mat6)(h:SphereSpin.even A)(v:V4):A *ᵥ liftSeed v=liftSeed (upper A *ᵥ v):=by
 ext p;rcases p with p|p
 · exact congrFun (upper_mulVec_seed A v) p
 · simp [liftSeed,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,lower_even_zero A h]
lemma biv_read(i:Fin 3):upper (γ (first i)*γ (second i))=rB i:=by
 fin_cases i<;>rfl
lemma biv_even(i:Fin 3):SphereSpin.even (γ (first i)*γ (second i)):=by
 simpa only [slash_axis] using even_slash_product (axis (first i)) (axis (second i))
lemma biv_seed(i:Fin 3):(γ (first i)*γ (second i)) *ᵥ seed8=Complex.I • seed8:=by
 unfold seed8
 rw [even_seed _ (biv_even i),biv_read]
 have E:=weight_eigen true true i
 have W:weights true true i=1:=by fin_cases i<;>norm_num [weights,eSign]
 rw [W,mul_one] at E
 rw [singlet,E]
 ext p;rcases p with p|p<;>simp [liftSeed]
lemma second_seed(i:Fin 3):γ (second i) *ᵥ seed8=Complex.I • (γ (first i) *ᵥ seed8):=by
 have H:=congrArg (fun w:Spin6→ℂ=>γ (first i) *ᵥ w) (biv_seed i)
 rw [Matrix.mulVec_mulVec,←mul_assoc,square,one_mul,Matrix.mulVec_smul] at H
 exact H
lemma first_seed(i:Fin 3):-(γ (first i) *ᵥ seed8)=Complex.I • (γ (second i) *ᵥ seed8):=by
 rw [second_seed,smul_smul,Complex.I_mul_I,neg_one_smul]
lemma ambient_sum(v:SV):slash v *ᵥ seed8=
 (v 0) • (γ 0 *ᵥ seed8)+(v 1) • (γ 1 *ᵥ seed8)+
 (v 2) • (γ 2 *ᵥ seed8)+(v 3) • (γ 3 *ᵥ seed8)+
 (v 4) • (γ 4 *ᵥ seed8)+(v 5) • (γ 5 *ᵥ seed8):=by
 unfold slash
 rw [Matrix.sum_mulVec]
 simp only [Matrix.smul_mulVec,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 -- Fin.succ numerals are the literal coordinate labels.
 change v 0 • (γ 0 *ᵥ seed8)+(v 1 • (γ 1 *ᵥ seed8)+(v 2 • (γ 2 *ᵥ seed8)+
  (v 3 • (γ 3 *ᵥ seed8)+(v 4 • (γ 4 *ᵥ seed8)+v 5 • (γ 5 *ᵥ seed8)))))=_
 abel
theorem pure_seed(v:SV):slash (Jv v) *ᵥ seed8=Complex.I • (slash v *ᵥ seed8):=by
 rw [ambient_sum,ambient_sum]
 have H0:γ 1 *ᵥ seed8=Complex.I • (γ 0 *ᵥ seed8):=second_seed 0
 have H1:γ 3 *ᵥ seed8=Complex.I • (γ 2 *ᵥ seed8):=second_seed 1
 have H2:γ 5 *ᵥ seed8=Complex.I • (γ 4 *ᵥ seed8):=second_seed 2
 rw [show Jv v 0= -v 1 from rfl,show Jv v 1=v 0 from rfl,
  show Jv v 2= -v 3 from rfl,show Jv v 3=v 2 from rfl,
  show Jv v 4= -v 5 from rfl,show Jv v 5=v 4 from rfl,H0,H1,H2]
 have e(x:ℂ):Complex.I*(x*Complex.I)= -x:=by
  rw [←mul_assoc,mul_comm Complex.I x,mul_assoc,Complex.I_mul_I,mul_neg_one]
 simp only [smul_add,smul_smul,e]
 module

theorem normal_plane(v:SV)(hv:SphereSpin.inner v v=1):
 pairSlash v (Jv v) *ᵥ singlet=Complex.I • singlet:=by
 have H:=congrArg (fun w:Spin6→ℂ=>slash v *ᵥ w) (pure_seed v)
 rw [Matrix.mulVec_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec,normal_square v hv,Matrix.one_mulVec] at H
 have Q:=congrArg upperV H
 unfold seed8 at Q
 rw [upper_mulVec_seed] at Q
 exact Q

#print axioms pure_seed
#print axioms normal_plane
end AdS5CFT4.SUSY.IIBSpin.HolomorphicGiant
