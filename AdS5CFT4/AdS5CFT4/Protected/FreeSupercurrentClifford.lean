import AdS5CFT4.Protected.RS5EuclideanAlgebra

/-! Selected free four-dimensional N=1 vector multiplet component
inside N=4. The field-strength/gaugino supercurrent uses the actual
four spacetime Clifford generators, i.e. the tangential subset of
the five-dimensional Euclidean coframe representation. This is not
the full nonlinear N=4 Noether current. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5.FreeCurrent
open AdS5CFT4.SUSY.SchurKK Matrix Finset
open scoped BigOperators
abbrev D:=Fin 4
def γ(a:D):Mat:=Γ a.succ
def γ2(a b:D):Mat:=gamma2 a.succ b.succ
def γ3(a b c:D):Mat:=gamma3 a.succ b.succ c.succ
def δ₄(a b:D):ℂ:=if a=b then 1 else 0
lemma square(a:D):γ a*γ a=1:=gamma_square _
lemma anti{a b:D}(h:a≠b):γ a*γ b= -(γ b*γ a):=gamma_anti (by simpa using h)
lemma two_expand(a b:D):γ2 a b=γ a*γ b-δ₄ a b • (1:Mat):=by
  simpa [γ2,γ,δ₄,de] using gamma2_expand a.succ b.succ
lemma three_expand(a b c:D):γ2 b c*γ a=γ3 b c a+δ₄ b a • (-γ c)+δ₄ c a • γ b:=by
  unfold γ3
  rw [two_expand,gamma3_expand]
  simp only [γ,δ₄,de,Fin.succ_inj,sub_mul,smul_mul_assoc,one_mul,smul_neg]
  module
lemma two_conjugation(a b c:D)(h:b≠c):
    γ a*γ2 b c*γ a=(if a=b∨a=c then -(1:ℂ) else 1) • γ2 b c:=by
  have H:γ2 b c=γ b*γ c:=by unfold γ2 gamma2 γ;simp [h]
  rw [H]
  by_cases E:a=b
  · subst b;rw [←mul_assoc,square,one_mul,anti (Ne.symm h)];simp
  by_cases F:a=c
  · subst c
    have P:γ a*(γ b*γ a)*γ a=γ a*γ b:=by
      calc _=γ a*(γ b*(γ a*γ a)):=by noncomm_ring
           _=_:=by rw [square,mul_one]
    rw [P,anti E];simp [E]
  have P:γ a*(γ b*γ c)=(γ b*γ c)*γ a:=by
    rw [←mul_assoc,anti E,neg_mul,mul_assoc,anti F,mul_neg,neg_neg,mul_assoc]
  rw [P,mul_assoc,square,mul_one];simp [E,F]
theorem gamma_two_trace(b c:D): (∑a:D,γ a*γ2 b c*γ a)=0:=by
  by_cases H:b=c
  · subst c;simp [γ2,gamma2]
  simp_rw [two_conjugation _ b c H,←sum_smul]
  have E:(∑a:D,if a=b∨a=c then -(1:ℂ) else 1)=0:=by
    fin_cases b <;>fin_cases c <;>simp_all [Fin.sum_univ_four]
  rw [E,zero_smul]
def current(F:D→D→ℂ)(spin0:V)(a:D):V:=
    (1/2:ℂ) • ∑b:D,∑c:D,(F b c) • ((γ2 b c*γ a) *ᵥ spin0)
theorem actual_gamma_trace(F:D→D→ℂ)(spin0:V):(∑a:D,γ a *ᵥcurrent F spin0 a)=0:=by
  unfold current
  simp_rw [Matrix.mulVec_smul,←smul_sum,Matrix.mulVec_sum,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
  rw [sum_comm]
  have E(b:D):(∑a:D,∑c:D,F b c • ((γ a*(γ2 b c*γ a)) *ᵥspin0))=0:=by
    rw [sum_comm]
    simp_rw [←smul_sum,←Matrix.sum_mulVec,←mul_assoc,gamma_two_trace,Matrix.zero_mulVec,smul_zero,Finset.sum_const_zero]
  simp [E]
/-! Conservation from selected local *actual derivative jets*.
T a b c = ∂ₐF_bc, J a = ∂ₐλ, with Maxwell Bianchi/equation
and free Weyl Dirac equation as explicit independent hypotheses. -/
lemma gamma3_cyclic(a b c:D):γ3 a b c=γ3 b c a:=by
  unfold γ3 gamma3
  by_cases H:a=b∨a=c∨b=c
  · have E:b=c∨b=a∨c=a:=by
      rcases H with H|H|H
      · exact Or.inr (Or.inl H.symm)
      · exact Or.inr (Or.inr H.symm)
      · exact Or.inl H
    simp [H,E]
  have h₁:a≠b:=fun E=>H (Or.inl E)
  have h₂:a≠c:=fun E=>H (Or.inr (Or.inl E))
  have h₃:b≠c:=fun E=>H (Or.inr (Or.inr E))
  have K:¬(b=c∨b=a∨c=a):=by
    rintro (J|J|J)
    · exact h₃ J
    · exact h₁ J.symm
    · exact h₂ J.symm
  simp only [Fin.succ_inj,if_neg H,if_neg K]
  change γ a*γ b*γ c=γ b*γ c*γ a
  rw [anti h₁,neg_mul,mul_assoc,anti h₂,mul_neg,neg_neg,mul_assoc]
lemma gamma3_Bianchi(T:D→D→D→ℂ)(hB:∀a b c:D,T a b c+T b c a+T c a b=0):
    (∑a:D,∑b:D,∑c:D,T a b c • γ3 b c a)=0:=by
  let L:=∑a:D,∑b:D,∑c:D,T a b c • γ3 b c a
  have E:(∑a:D,∑b:D,∑c:D,T b c a • γ3 b c a)=L:=by
    rw [sum_comm];unfold L
    apply sum_congr rfl;intro b hb;rw [sum_comm]
    apply sum_congr rfl;intro c hc
    apply sum_congr rfl;intro a ha
    rw [gamma3_cyclic b c a]
  have F:(∑a:D,∑b:D,∑c:D,T c a b • γ3 b c a)=L:=by
    have H(a:D):(∑b:D,∑c:D,T c a b • γ3 b c a)=∑c:D,∑b:D,T c a b • γ3 b c a:=by rw [sum_comm]
    simp_rw [H];rw [sum_comm];unfold L
    apply sum_congr rfl;intro c hc
    apply sum_congr rfl;intro a ha
    apply sum_congr rfl;intro b hb
    rw [gamma3_cyclic a b c]
  have Z:L+L+L=(0:Mat):=by
    calc _=L+(∑a:D,∑b:D,∑c:D,T b c a • γ3 b c a)+(∑a:D,∑b:D,∑c:D,T c a b • γ3 b c a):=by rw [E,F]
         _=(∑a:D,∑b:D,∑c:D,(T a b c+T b c a+T c a b) • γ3 b c a):=by unfold L;simp_rw [add_smul,sum_add_distrib]
         _=0:=by simp [hB]
  have Z':(3:ℂ) • L=0:=by rw [show (3:ℂ) • L=L+L+L by module,Z]
  exact (smul_eq_zero.mp Z').resolve_left (by norm_num)
lemma Maxwell_first(T:D→D→D→ℂ)(hM:∀c:D,∑a:D,T a a c=0):
    (∑a:D,∑b:D,∑c:D,(T a b c*δ₄ b a) • γ c)=0:=by
  have E(a:D):(∑b:D,∑c:D,(T a b c*δ₄ b a) • γ c)=∑c:D,T a a c • γ c:=by
    rw [sum_eq_single a]
    · simp [δ₄]
    · intro b hb h;simp [δ₄,h]
    · simp
  simp_rw [E];rw [sum_comm]
  simp_rw [←sum_smul,hM,zero_smul,sum_const_zero]
lemma Maxwell_second(T:D→D→D→ℂ)(hM:∀c:D,∑a:D,T a a c=0)(hA:∀a b c:D,T a b c= -T a c b):
    (∑a:D,∑b:D,∑c:D,(T a b c*δ₄ c a) • γ b)=0:=by
  have E(a b:D):(∑c:D,(T a b c*δ₄ c a) • γ b)=T a b a • γ b:=by
    rw [sum_eq_single a]
    · simp [δ₄]
    · intro c hc h;simp [δ₄,h]
    · simp
  simp_rw [E];rw [sum_comm]
  have F(b:D):(∑a:D,T a b a)=0:=by
    simp_rw [show ∀a:D,T a b a= -T a a b from fun a=>hA a b a,sum_neg_distrib,hM,neg_zero]
  simp_rw [←sum_smul,F,zero_smul,sum_const_zero]
theorem Maxwell_spinor_current_conservation(F:D→D→ℂ)(spin0:V)(T:D→D→D→ℂ)(J:D→V)
    (hB:∀a b c:D,T a b c+T b c a+T c a b=0)(hM:∀c:D,∑a:D,T a a c=0)
    (hA:∀a b c:D,T a b c= -T a c b)(hDirac:(∑a:D,γ a *ᵥJ a)=0):
    (∑a:D,(current (T a) spin0 a+current F (J a) a))=0:=by
  have K:(∑a:D,∑b:D,∑c:D,T a b c • (γ2 b c*γ a))=0:=by
    simp_rw [three_expand,smul_add,smul_smul,smul_neg,sum_add_distrib,sum_neg_distrib]
    rw [gamma3_Bianchi T hB,Maxwell_first T hM,Maxwell_second T hM hA]
    simp
  unfold current
  simp_rw [sum_add_distrib,←smul_sum,←Matrix.smul_mulVec,←Matrix.sum_mulVec]
  -- group the product rule's Maxwell term first, then the Weyl term
  have E:(∑a:D,(∑b:D,∑c:D,T a b c • (γ2 b c*γ a)) *ᵥspin0)=0:=by rw [←Matrix.sum_mulVec,K,Matrix.zero_mulVec]
  have G:(∑a:D,(∑b:D,∑c:D,F b c • (γ2 b c*γ a)) *ᵥJ a)=0:=by
    simp_rw [Matrix.sum_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec]
    rw [sum_comm]
    have Q(b:D):(∑a:D,∑c:D,F b c • (γ2 b c *ᵥ(γ a *ᵥJ a)))=0:=by
      rw [sum_comm];simp_rw [←smul_sum,←Matrix.mulVec_sum,hDirac,Matrix.mulVec_zero,smul_zero,sum_const_zero]
    simp_rw [Matrix.mulVec_mulVec] at Q
    simp [Q]
  rw [K,Matrix.zero_mulVec,G]
  simp
#print axioms gamma_two_trace
#print axioms actual_gamma_trace
#print axioms Maxwell_spinor_current_conservation
end AdS5CFT4.Protected.RS5.FreeCurrent
