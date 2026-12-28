import AdS5CFT4.Protected.GravitinoSpinCurvature
import AdS5CFT4.Protected.GravitinoExternalReduction
/-! The actual local massless spin-3/2 gauge degeneracy in AdS5.
Given a twice differentiable spinor parameter (the antisymmetric
second jets are its actual checked AdS spin curvature), evaluate
the Rarita–Schwinger response to δψ_a=∇_aε−(m/3)γ_aε.
No global gauge fixing or boundary counterterms are assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.Gravitino
open AdS5CFT4.SUSY.IIBSpin Matrix Finset Complex
open scoped BigOperators
lemma gamma3_swap_last(a b c:I):gamma3 a b c= -gamma3 a c b:=by
 rw [gamma3_cycle a b c]
 exact gamma3_swap c a b
def secondAntisym(B:VectorJet):VectorJet:=fun b c=>B b c-B c b
lemma second_antisym_row(a:I)(B:VectorJet):
 fiveDerivative a B=(1/2:ℂ) • fiveDerivative a (secondAntisym B):=by
 unfold fiveDerivative secondAntisym
 simp_rw [Matrix.mulVec_sub,sum_sub_distrib]
 have E:(∑b:I,∑c:I,gamma3 a b c *ᵥ B c b)= -(∑b:I,∑c:I,gamma3 a b c *ᵥ B b c):=by
   rw [sum_comm]
   have F(b c:I):gamma3 a c b *ᵥB b c= -(gamma3 a b c *ᵥB b c):=by rw [gamma3_swap_last a c b,Matrix.neg_mulVec]
   simp_rw [F,Finset.sum_neg_distrib]
 rw [E]
 module
theorem curvature_row{L z:ℝ}(hL:0<L)(hz:0<z)(a:I)(w:V4)(B:VectorJet)
 (hB:∀b c:I,B b c-B c b=spinCurvFrame L z b c *ᵥw):
 fiveDerivative a B=(3/(L:ℂ)^2) • (ga a *ᵥw):=by
 rw [second_antisym_row]
 unfold fiveDerivative secondAntisym
 simp_rw [hB,actual_frame_curvature hL hz]
 have E(b c:I):gamma3 a b c *ᵥ((if b=c then 0 else (-1/(2*(L:ℂ)^2)) • (gLower b*gLower c)) *ᵥw)=
   (-1/(2*(L:ℂ)^2)) • ((gamma3 a b c*(gLower b*gLower c)) *ᵥw):=by
   by_cases H:b=c
   · subst c;simp [gamma3,Matrix.zero_mulVec,Matrix.mulVec_zero]
   · rw [if_neg H,Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
 simp_rw [E,←smul_sum,←Matrix.sum_mulVec,gamma3_curvature_out,Matrix.smul_mulVec,smul_smul]
 have K:(1/2:ℂ)*((-1/(2*(L:ℂ)^2))*(-12))=3/(L:ℂ)^2:=by ring
 rw [K]
def gaugeVector(m:ℂ)(w:V4)(P:VectorSpin):VectorSpin:=fun a=>P a-(m/3) • (gLower a *ᵥw)
def gaugeJet(m:ℂ)(P:VectorSpin)(B:VectorJet):VectorJet:=fun b c=>B b c-(m/3) • (gLower c *ᵥP b)
lemma gauge_mass_shift(m:ℂ)(a:I)(w:V4)(P:VectorSpin):
 fiveMass a (gaugeVector m w P)=fiveMass a P-(4*m/3) • (ga a *ᵥw):=by
 unfold fiveMass gaugeVector
 simp_rw [Matrix.mulVec_sub,Matrix.mulVec_smul,sum_sub_distrib,←smul_sum,Matrix.mulVec_mulVec,←Matrix.sum_mulVec,gamma2_last,Matrix.smul_mulVec,smul_smul]
 congr 2;ring
lemma gauge_derivative_shift(m:ℂ)(a:I)(P:VectorSpin)(B:VectorJet):
 fiveDerivative a (gaugeJet m P B)=fiveDerivative a B-m • fiveMass a P:=by
 unfold fiveDerivative gaugeJet
 simp_rw [Matrix.mulVec_sub,Matrix.mulVec_smul,sum_sub_distrib,←smul_sum,Matrix.mulVec_mulVec]
 have E(b:I):(∑c:I,(gamma3 a b c*gLower c) *ᵥP b)=(3:ℂ) • (gamma2 a b *ᵥP b):=by
   rw [←Matrix.sum_mulVec,gamma3_last,Matrix.smul_mulVec]
 simp_rw [E,←smul_sum,smul_smul]
 have H:(m/3)*(3:ℂ)=m:=by ring
 rw [H]
 rfl
theorem actual_gauge_variation{L z:ℝ}(hL:0<L)(hz:0<z)(m:ℂ)(a:I)(w:V4)(P:VectorSpin)(B:VectorJet)
 (hB:∀b c:I,B b c-B c b=spinCurvFrame L z b c *ᵥw):
 fiveRS m a (gaugeVector m w P) (gaugeJet m P B)=
 (3/(L:ℂ)^2-4*m^2/3) • (ga a *ᵥw):=by
 unfold fiveRS
 rw [gauge_mass_shift,gauge_derivative_shift,curvature_row hL hz a w B hB]
 module
theorem massless_gauge{L z:ℝ}(hL:0<L)(hz:0<z)(m:ℂ)(hm:m=3/(2*(L:ℂ))∨m= -3/(2*(L:ℂ)))
 (a:I)(w:V4)(P:VectorSpin)(B:VectorJet)
 (hB:∀b c:I,B b c-B c b=spinCurvFrame L z b c *ᵥw):
 fiveRS m a (gaugeVector m w P) (gaugeJet m P B)=0:=by
 rw [actual_gauge_variation hL hz m a w P B hB]
 have H:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
 have E:3/(L:ℂ)^2-4*m^2/3=0:=by rcases hm with e|e <;>rw [e] <;>field_simp [H] <;>ring
 rw [E,zero_smul]
end AdS5CFT4.Protected.Gravitino
#print axioms AdS5CFT4.Protected.Gravitino.actual_gauge_variation
#print axioms AdS5CFT4.Protected.Gravitino.massless_gauge
