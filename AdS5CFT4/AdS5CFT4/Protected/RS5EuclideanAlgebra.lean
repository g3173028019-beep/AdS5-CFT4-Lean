import AdS5CFT4.SUSY.SchurAdS5Connection
import Mathlib.Tactic.Module

/-! Euclidean AdS5 massless Rarita–Schwinger action sector, radial
index 0 and four spacetime tangent directions. Clifford matrices
and actual Cartan coframe are the pre-existing SchurKK objects;
no internal S5 spinor matrices are substituted. Distinct increasing
gamma products are the original antisymmetrized matrices. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5
open AdS5CFT4.SUSY.SchurKK Matrix Finset Complex
open scoped BigOperators
abbrev I:=Fin 5
abbrev V:=Spin→ℂ
abbrev VS:=I→V
abbrev Jet:=I→I→V
def de(i j:I):ℂ:=if i=j then 1 else 0
def gamma2(i j:I):Mat:=if i=j then 0 else Γ i*Γ j
def gamma3(i j k:I):Mat:=if i=j∨i=k∨j=k then 0 else Γ i*Γ j*Γ k
lemma cliff_matrix (i j:I):Γ i*Γ j+Γ j*Γ i=(2*de i j) • (1:Mat):=by
  rw [gamma_cliff];by_cases H:i=j <;>simp [de,H]
lemma left_swap (i j:I):Γ i*Γ j= -(Γ j*Γ i)+(2*de i j) • (1:Mat):=by
  have H:=cliff_matrix i j
  rw [←H];module
lemma gamma2_expand(i j:I):gamma2 i j=Γ i*Γ j-de i j • (1:Mat):=by
  unfold gamma2 de
  by_cases H:i=j
  · subst j;simp [gamma_square]
  · simp [H]
lemma gamma3_expand(a b c:I):
  gamma3 a b c=Γ a*Γ b*Γ c-de a b • Γ c+de a c • Γ b-de b c • Γ a:=by
  unfold gamma3 de
  by_cases h:a=b
  · subst b
    by_cases e:a=c
    · subst c;simp [gamma_square]
    · simp [gamma_square,e]
  by_cases e:a=c
  · subst c
    rw [mul_assoc,gamma_anti (Ne.symm h),mul_neg,←mul_assoc,gamma_square,one_mul]
    simp [h,Ne.symm h]
  by_cases f:b=c
  · subst c;rw [mul_assoc,gamma_square,mul_one];simp [h]
  simp [h,e,f]
def traceSpin(v:VS):V:=∑a:I,Γ a *ᵥ v a
def divergence(A:Jet):V:=∑a:I,A a a
def diracVector(A:Jet)(a:I):V:=∑b:I,Γ b *ᵥ A b a
def massRow(a:I)(ψ:VS):V:=∑b:I,gamma2 a b *ᵥψ b
def derivativeRow(a:I)(A:Jet):V:=∑b:I,∑c:I,gamma3 a b c *ᵥ A b c
def RS(m:ℂ)(a:I)(ψ:VS)(A:Jet):V:=derivativeRow a A+m • massRow a ψ
lemma de_sum_left(a:I)(X:I→V):(∑b:I,de a b • X b)=X a:=by
  unfold de;rw [sum_eq_single a]
  · simp
  · intro b hb h;simp [Ne.symm h]
  · simp
lemma de_sum_right(a:I)(X:I→V):(∑b:I,de b a • X b)=X a:=by
  unfold de;rw [sum_eq_single a]
  · simp
  · intro b hb h;simp [h]
  · simp
theorem actual_mass_row(a:I)(ψ:VS)(h:traceSpin ψ=0):massRow a ψ= -ψ a:=by
  unfold massRow
  simp_rw [gamma2_expand,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sum_sub_distrib,
    ←Matrix.mulVec_mulVec,←Matrix.mulVec_sum,de_sum_left]
  rw [show (∑b:I,Γ b *ᵥψ b)=traceSpin ψ from rfl,h,Matrix.mulVec_zero,zero_sub]
theorem actual_derivative_row(a:I)(A:Jet)(hJ:∀b:I,traceSpin (A b)=0)(hD:divergence A=0):
    derivativeRow a A=diracVector A a:=by
  have E(b c:I):gamma3 a b c *ᵥ A b c=
    Γ a *ᵥ(Γ b *ᵥ(Γ c *ᵥ A b c))-de a b • (Γ c *ᵥ A b c)+
       de a c • (Γ b *ᵥ A b c)-de b c • (Γ a *ᵥ A b c):=by
    rw [gamma3_expand]
    simp only [Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec]
  have E1(b:I):(∑c:I,Γ a *ᵥ(Γ b *ᵥ(Γ c *ᵥ A b c)))=0:=by
    rw [←Matrix.mulVec_sum,←Matrix.mulVec_sum,show (∑c:I,Γ c *ᵥ A b c)=traceSpin (A b) from rfl,hJ,Matrix.mulVec_zero,Matrix.mulVec_zero]
  have E2(b:I):(∑c:I,de a b • (Γ c *ᵥ A b c))=0:=by
    rw [←smul_sum,show (∑c:I,Γ c *ᵥ A b c)=traceSpin (A b) from rfl,hJ,smul_zero]
  have E3(b:I):(∑c:I,de a c • (Γ b *ᵥ A b c))=Γ b *ᵥ A b a:=de_sum_left a _
  have E4(b:I):(∑c:I,de b c • (Γ a *ᵥ A b c))=Γ a *ᵥ A b b:=de_sum_left b _
  have F(b:I):(∑c:I,gamma3 a b c *ᵥ A b c)=Γ b *ᵥ A b a-Γ a *ᵥ A b b:=by
    simp_rw [E,sum_sub_distrib,sum_add_distrib,sum_sub_distrib]
    rw [E1,E2,E3,E4];simp
  unfold derivativeRow
  simp_rw [F,sum_sub_distrib,←Matrix.mulVec_sum]
  rw [show (∑b:I,A b b)=divergence A from rfl,hD,Matrix.mulVec_zero,sub_zero]
  rfl
theorem genuine_transverse_RS(m:ℂ)(a:I)(ψ:VS)(A:Jet)
   (hT:traceSpin ψ=0)(hJ:∀b:I,traceSpin (A b)=0)(hD:divergence A=0):
    RS m a ψ A=diracVector A a-m • ψ a:=by
  unfold RS
  rw [actual_mass_row a ψ hT,actual_derivative_row a A hJ hD]
  module
/-- The actual radial boundary variation on gamma-traceless fields
has the ordinary Dirac flux, not a scalar second-derivative flux. -/
theorem boundary_flux_row (a:I)(ha:a≠0)(v:VS)(h0:v 0=0)(hT:traceSpin v=0):
    (∑b:I,gamma3 a 0 b *ᵥv b)=Γ 0 *ᵥv a:=by
  have E:de a 0=0:=by simp [de,ha]
  have F(b:I):gamma3 a 0 b *ᵥ v b=Γ a *ᵥ(Γ 0 *ᵥ(Γ b *ᵥv b))+
        de a b • (Γ 0 *ᵥv b)-de 0 b • (Γ a *ᵥv b):=by
    rw [gamma3_expand,E,zero_smul,sub_zero]
    simp only [Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec]
  simp_rw [F,sum_sub_distrib,sum_add_distrib,←Matrix.mulVec_sum]
  rw [show (∑b:I,Γ b *ᵥv b)=traceSpin v from rfl,hT,Matrix.mulVec_zero,Matrix.mulVec_zero,
    de_sum_left,de_sum_left,h0,Matrix.mulVec_zero,zero_add,sub_zero]
#print axioms genuine_transverse_RS
#print axioms boundary_flux_row
end AdS5CFT4.Protected.RS5
