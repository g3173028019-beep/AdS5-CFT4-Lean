import AdS5CFT4.Protected.GravitinoGaugeVariation
import AdS5CFT4.Protected.GravitinoInternalConstraint
/-! The massive vector-spinor gamma trace constraints. For genuine
twice differentiable covariant jets satisfying the supplied
constant-curvature AdS commutator, the differentiated RS equation
and gamma contraction force the trace at every massive value
except the physical massless gauge points. The spin curvature was
computed from the original spin connection; the vector curvature
term is made an explicit constant-curvature tensor input.
No claim of global gauge fixing or boundary conditions. -/
noncomputable section
namespace AdS5CFT4.Protected.Gravitino
open AdS5CFT4.SUSY.IIBSpin Matrix Finset Complex
open scoped BigOperators
theorem gamma_contracted_RS(m:ℂ)(ψ:VectorSpin)(A:VectorJet):
 (∑a:I,gLower a *ᵥfiveRS m a ψ A)=(3:ℂ) • gammaTwoDerivative A+(4*m) • gammaTrace ψ:=by
 unfold fiveRS fiveDerivative fiveMass
 simp_rw [Matrix.mulVec_add,Matrix.mulVec_smul,sum_add_distrib,←smul_sum,Matrix.mulVec_sum,Matrix.mulVec_mulVec]
 have E:(∑a:I,∑b:I,∑c:I,(gLower a*gamma3 a b c) *ᵥA b c)=
   ∑b:I,∑c:I,∑a:I,(gLower a*gamma3 a b c) *ᵥA b c:=by
   rw [sum_comm]
   apply sum_congr rfl;intro b hb;rw [sum_comm]
 rw [E,sum_comm (f:=fun a c:I=>(gLower a*gamma2 a c) *ᵥψ c)]
 simp_rw [←Matrix.sum_mulVec,first_three,first_two,Matrix.smul_mulVec,←smul_sum]
 unfold gammaTwoDerivative gammaTrace
 module
abbrev SecondVectorJet:=I→I→I→V4
def fiveDivergence(m:ℂ)(A:VectorJet)(B:SecondVectorJet):V4:=
 (∑a:I,∑b:I,∑c:I,gamma3 a b c *ᵥ B a b c)+m • gammaTwoDerivative A
def vectorCurvature(L:ℝ)(ψ:VectorSpin)(a b c:I):V4:=
 (1/(L:ℂ)^2) • (metric a c • ψ b-metric b c • ψ a)
lemma vector_curvature_annihilates(L:ℝ)(ψ:VectorSpin)(a b c:I):
 gamma3 a b c *ᵥvectorCurvature L ψ a b c=0:=by
 by_cases h:a=c
 · subst c;simp [gamma3]
 by_cases h':b=c
 · subst c;simp [gamma3]
 simp [vectorCurvature,metric,h,h',Matrix.mulVec_zero]
lemma covariant_second_antisym(B:SecondVectorJet):
 (∑a:I,∑b:I,∑c:I,gamma3 a b c *ᵥ B a b c)=
 (1/2:ℂ) • (∑a:I,∑b:I,∑c:I,gamma3 a b c *ᵥ(B a b c-B b a c)):=by
 simp_rw [Matrix.mulVec_sub,sum_sub_distrib]
 have E:(∑a:I,∑b:I,∑c:I,gamma3 a b c *ᵥ B b a c)=
   -(∑a:I,∑b:I,∑c:I,gamma3 a b c *ᵥ B a b c):=by
   rw [sum_comm]
   have F(a b c:I):gamma3 b a c *ᵥ B a b c= -(gamma3 a b c *ᵥ B a b c):=by rw [gamma3_swap b a c,Matrix.neg_mulVec]
   simp_rw [F,Finset.sum_neg_distrib]
 rw [E]
 module
theorem divergence_read{L z:ℝ}(hL:0<L)(hz:0<z)(m:ℂ)(ψ:VectorSpin)(A:VectorJet)(B:SecondVectorJet)
 (hB:∀a b c:I,B a b c-B b a c=spinCurvFrame L z a b *ᵥψ c+vectorCurvature L ψ a b c):
 fiveDivergence m A B=(3/(L:ℂ)^2) • gammaTrace ψ+m • gammaTwoDerivative A:=by
 unfold fiveDivergence
 rw [covariant_second_antisym B]
 simp_rw [hB,Matrix.mulVec_add,vector_curvature_annihilates,add_zero,actual_frame_curvature hL hz]
 have E(a b c:I):gamma3 a b c *ᵥ((if a=b then 0 else (-1/(2*(L:ℂ)^2)) • (gLower a*gLower b)) *ᵥψ c)=
   (-1/(2*(L:ℂ)^2)) • ((gamma3 a b c*(gLower a*gLower b)) *ᵥψ c):=by
   by_cases h:a=b
   · subst b;simp [gamma3,Matrix.zero_mulVec,Matrix.mulVec_zero]
   · rw [if_neg h,Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
 simp_rw [E,←smul_sum,smul_smul]
 rw [show (∑a:I,∑b:I,∑c:I,(gamma3 a b c*(gLower a*gLower b)) *ᵥψ c)=
   ∑c:I,∑a:I,∑b:I,(gamma3 a b c*(gLower a*gLower b)) *ᵥψ c by
   calc _=∑a:I,∑c:I,∑b:I,(gamma3 a b c*(gLower a*gLower b)) *ᵥψ c:=by
          apply sum_congr rfl;intro a _;rw [sum_comm]
        _=_:=by rw [sum_comm]]
 simp_rw [←Matrix.sum_mulVec,gamma3_curvature_div,Matrix.smul_mulVec,←smul_sum]
 rw [show (∑c:I,ga c *ᵥψ c)=gammaTrace ψ from rfl]
 module
theorem massive_constraints{L z:ℝ}(hL:0<L)(hz:0<z)(m:ℂ)(hMass:3/(L:ℂ)^2-4*m^2/3≠0)
 (ψ:VectorSpin)(A:VectorJet)(B:SecondVectorJet)
 (hB:∀a b c:I,B a b c-B b a c=spinCurvFrame L z a b *ᵥψ c+vectorCurvature L ψ a b c)
 (hEq:∀a:I,fiveRS m a ψ A=0)(hDiv:fiveDivergence m A B=0):
 gammaTrace ψ=0∧gammaTwoDerivative A=0:=by
 have F:=gamma_contracted_RS m ψ A
 simp_rw [hEq,Matrix.mulVec_zero,Finset.sum_const_zero] at F
 have D:=divergence_read hL hz m ψ A B hB
 rw [hDiv] at D
 have T:(3/(L:ℂ)^2-4*m^2/3) • gammaTrace ψ=0:=by
   ext i
   have F':=congrFun F i
   have D':=congrFun D i
   simp only [Pi.zero_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at F' D' ⊢
   linear_combination -D'+m/3*F'
 have H:gammaTrace ψ=0:=(smul_eq_zero.mp T).resolve_left hMass
 rw [H,smul_zero,add_zero] at F
 exact ⟨H,(smul_eq_zero.mp F.symm).resolve_left (by norm_num)⟩
end AdS5CFT4.Protected.Gravitino
#print axioms AdS5CFT4.Protected.Gravitino.gamma_contracted_RS
#print axioms AdS5CFT4.Protected.Gravitino.massive_constraints
