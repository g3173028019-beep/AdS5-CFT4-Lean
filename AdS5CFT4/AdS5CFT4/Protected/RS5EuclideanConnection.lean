import AdS5CFT4.Protected.RS5EuclideanAlgebra

/-! Euclidean Rarita–Schwinger uses the full verified Poincare
coframe connection, including *covariant vector-index* transport.
The trace connection, divergence correction −9ψ₀/(2z),
and the extra vector term −Γ_aψ₀ are derived rather than erased. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5
open AdS5CFT4.SUSY.SchurKK Matrix Finset
open scoped BigOperators
def vConn(z:ℝ)(b a:I)(v:VS):V:=∑j:I,(omega z b j a:ℂ) • v j
theorem actual_vector_connection(z:ℝ)(b a:I)(v:VS):
    vConn z b a v=(de b a/(z:ℂ)) • v 0-(de a 0/(z:ℂ)) • v b:=by
  fin_cases b <;>fin_cases a <;>simp [vConn,omega,δ,de,Fin.sum_univ_five] <;>push_cast <;>module
lemma physical_spin_connection(z:ℝ)(b:I):
    spinConn z b=if b=0 then 0 else (-1/(2*(z:ℂ))) • (Γ b*Γ 0):=by
  rw [actual_spinConn]
  by_cases H:b=0
  · subst b;simp
  · rw [if_neg H,gamma_anti (Ne.symm H)]
    by_cases E:(z:ℂ)=0
    · simp [E]
    · module
lemma gamma_connection_comm(z:ℝ)(b a:I):
    Γ a*spinConn z b-spinConn z b*Γ a=
      (de a 0/(z:ℂ)) • Γ b-(de a b/(z:ℂ)) • Γ 0:=by
  rw [physical_spin_connection]
  by_cases H:b=0
  · subst b;simp
  rw [if_neg H]
  by_cases Z:(z:ℂ)=0
  · simp [Z]
  by_cases E:a=b
  · subst a
    rw [mul_smul_comm,smul_mul_assoc,←mul_assoc,gamma_square,one_mul,
       mul_assoc,gamma_anti (Ne.symm H),mul_neg,←mul_assoc,gamma_square,one_mul]
    simp [de,H];module
  by_cases F:a=0
  · subst a
    have P:Γ 0*(Γ b*Γ 0)= -Γ b:=by rw [←mul_assoc,gamma_anti (Ne.symm H),neg_mul,mul_assoc,gamma_square,mul_one]
    have R:(Γ b*Γ 0)*Γ 0=Γ b:=by rw [mul_assoc,gamma_square,mul_one]
    rw [mul_smul_comm,smul_mul_assoc,P,R]
    simp [de,H,Ne.symm H];module
  have P:Γ a*(Γ b*Γ 0)=(Γ b*Γ 0)*Γ a:=by
    rw [←mul_assoc,gamma_anti E,neg_mul,mul_assoc,gamma_anti F,mul_neg,neg_neg,mul_assoc]
  rw [mul_smul_comm,smul_mul_assoc,P,sub_self]
  simp [de,E,F]
def gammaVConn(z:ℝ)(b a:I):Mat:=∑j:I,(omega z b a j:ℂ) • Γ j
lemma gammaVConn_formula(z:ℝ)(b a:I):
    gammaVConn z b a=(de a 0/(z:ℂ)) • Γ b-(de a b/(z:ℂ)) • Γ 0:=by
  fin_cases b <;>fin_cases a <;>simp [gammaVConn,omega,δ,de,Fin.sum_univ_five] <;>push_cast <;>module
theorem trace_conn(z:ℝ)(b:I)(v:VS):
    (∑a:I,Γ a *ᵥ(spinConn z b *ᵥ v a-vConn z b a v))=spinConn z b *ᵥ traceSpin v:=by
  simp_rw [Matrix.mulVec_sub,sum_sub_distrib,Matrix.mulVec_mulVec]
  unfold vConn
  simp_rw [Matrix.mulVec_sum,Matrix.mulVec_smul]
  rw [show (∑a:I,∑j:I,(omega z b j a:ℂ) • (Γ a *ᵥv j))=
      ∑j:I,∑a:I,(omega z b j a:ℂ) • (Γ a *ᵥv j) by rw [sum_comm]]
  have E(j:I):(∑a:I,(omega z b j a:ℂ) • (Γ a *ᵥv j))=gammaVConn z b j *ᵥv j:=by
    unfold gammaVConn;simp_rw [Matrix.sum_mulVec,Matrix.smul_mulVec]
  simp_rw [E,←sum_sub_distrib,←Matrix.sub_mulVec,gammaVConn_formula,←gamma_connection_comm]
  have F(a:I):Γ a*spinConn z b-(Γ a*spinConn z b-spinConn z b*Γ a)=spinConn z b*Γ a:=by noncomm_ring
  simp_rw [F,←Matrix.mulVec_mulVec,←Matrix.mulVec_sum]
  rfl
theorem spin_div(z:ℝ)(v:VS)(h:traceSpin v=0):
    (∑b:I,spinConn z b *ᵥ v b)=(-1/(2*(z:ℂ))) • v 0:=by
  have E(b:I):spinConn z b *ᵥ v b=
      (1/(2*(z:ℂ))) • (Γ 0 *ᵥ(Γ b *ᵥv b))-
      (if b=0 then (1/(2*(z:ℂ))) • v 0 else 0):=by
    rw [physical_spin_connection]
    by_cases H:b=0
    · subst b;rw [if_pos rfl,Matrix.zero_mulVec,if_pos rfl,Matrix.mulVec_mulVec,gamma_square,Matrix.one_mulVec,sub_self]
    · rw [if_neg H,if_neg H,gamma_anti H,smul_neg,Matrix.neg_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,sub_zero]
      module
  simp_rw [E,sum_sub_distrib,←smul_sum,←Matrix.mulVec_sum,
    show (∑b:I,Γ b *ᵥv b)=traceSpin v from rfl,h,Matrix.mulVec_zero,smul_zero,sum_ite_eq',mem_univ,if_true,zero_sub]
  module
theorem vector_div(z:ℝ)(v:VS):
   (∑b:I,vConn z b b v)=(4/(z:ℂ)) • v 0:=by
  have E(b:I):vConn z b b v=(1/(z:ℂ)) • v 0-(1/(z:ℂ)) • (de b 0 • v b):=by
    rw [actual_vector_connection];simp only [de,ite_true,smul_smul];congr 1;rw [div_eq_mul_inv];ring
  simp_rw [E,sum_sub_distrib,←smul_sum,de_sum_right]
  simp only [sum_const,card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ]
  module
theorem vector_dirac(z:ℝ)(a:I)(v:VS)(h:traceSpin v=0):
    (∑b:I,Γ b *ᵥ vConn z b a v)=(1/(z:ℂ)) • (Γ a *ᵥv 0):=by
  have E(b:I):Γ b *ᵥvConn z b a v=(1/(z:ℂ)) • (de b a • (Γ b *ᵥv 0))-
      (de a 0/(z:ℂ)) • (Γ b *ᵥv b):=by
    rw [actual_vector_connection,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,smul_smul]
    congr 1;rw [div_eq_mul_inv];ring
  simp_rw [E,sum_sub_distrib,←smul_sum,de_sum_right,show (∑b:I,Γ b *ᵥv b)=traceSpin v from rfl,h,smul_zero,sub_zero]
lemma spin_dirac{z:ℝ}(hz:0<z):
    (∑b:I,Γ b*spinConn z b)=(-2/(z:ℂ)) • Γ 0:=by
  simp_rw [each_contract]
  norm_num [Fin.sum_univ_five]
  module
def coframeJet(z:ℝ)(v:VS)(P:Jet):Jet:=fun b a=>(z:ℂ) •
  (P b a+spinConn z b *ᵥv a-vConn z b a v)
theorem true_trace_jet(z:ℝ)(v:VS)(P:Jet)(hT:traceSpin v=0)(hP:∀b:I,traceSpin (P b)=0)(b:I):
    traceSpin (coframeJet z v P b)=0:=by
  unfold traceSpin coframeJet
  simp only [Matrix.mulVec_smul,←smul_sum,add_sub_assoc,Matrix.mulVec_add,sum_add_distrib]
  rw [show (∑a:I,Γ a *ᵥP b a)=traceSpin (P b) from rfl,hP,trace_conn,hT,Matrix.mulVec_zero]
  simp
theorem true_div_jet(z:ℝ)(v:VS)(P:Jet)(hT:traceSpin v=0):
    divergence (coframeJet z v P)=(z:ℂ) • (divergence P-(9/(2*(z:ℂ))) • v 0):=by
  unfold divergence coframeJet
  simp_rw [←smul_sum,sum_sub_distrib,sum_add_distrib,spin_div z v hT,vector_div]
  congr 1
  by_cases H:(z:ℂ)=0
  · simp [H]
  · module
theorem true_dirac_jet {z:ℝ}(hz:0<z)(v:VS)(P:Jet)(hT:traceSpin v=0)(a:I):
    diracVector (coframeJet z v P) a=(z:ℂ) • diracVector P a-
       (2:ℂ) • (Γ 0 *ᵥv a)-Γ a *ᵥv 0:=by
  unfold diracVector coframeJet
  simp_rw [Matrix.mulVec_smul,←smul_sum,Matrix.mulVec_sub,Matrix.mulVec_add,
    sum_sub_distrib,sum_add_distrib,Matrix.mulVec_mulVec,←Matrix.sum_mulVec,spin_dirac hz,
    Matrix.smul_mulVec,vector_dirac z a v hT]
  have D:(z:ℂ)≠0:=by exact_mod_cast hz.ne'
  ext j
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  field_simp [D];ring
#print axioms trace_conn
#print axioms true_div_jet
#print axioms true_dirac_jet
end AdS5CFT4.Protected.RS5
