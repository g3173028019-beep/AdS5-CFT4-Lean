import AdS5CFT4.Protected.ChargeThreeVectorBoundary
import AdS5CFT4.Protected.MixedEqualPairSpinProfile
import AdS5CFT4.Protected.ChargeThreeFourExchange

/-! True 33→J←pp equal-pair exchange at the second original derivative
vertex. The new potential produces two independent sums of four marked
contact integrals, before angular normalization. All actual bulk integrals
converge absolutely for separated points. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Vector
open Real MeasureTheory Set Filter Mellin Finset
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open Witten.VectorExchange (P I coord coord0 qcoord scalar_leg inner5 potential)
open Witten.VectorExchange.Three (A factor u)
open Witten.Graviton.EqualPair (currentP trueVector pairP actual_vector_contraction)
open Witten.Graviton.MixedTensor (pval)

def p(n:ℕ):ℝ:=pval (n+1)
def low1(n:ℕ):Weights:=Pair22.wN (n+1)
def low2(n:ℕ):Weights:=Pair33Four.lowered (p n) (by unfold p pval;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n])
def density33(n:ℕ)(a b c e:E4)(X:Point 4):ℝ:=X.1^(-(5:ℝ))*inner5
 (currentP (n+1) (coord 0 c) (coord 0 e) (coord X.1 X.2)) (A (coord 0 a) (coord 0 b) (coord X.1 X.2))

def terms(n:ℕ):Pair22.Combination 4:=
 ⟨![.single .ac,.single .ae,.single .bc,.single .be],![-p n/4,p n/4,p n/4,-p n/4]⟩

lemma scale_density(n:ℕ)(a b c e:E4)(X:Point 4):
 u (coord 0 a) (coord 0 b) (coord X.1 X.2)*density (low1 n) a b c e X=density (low2 n) a b c e X:=by
 unfold u density low1 low2 Pair22.wN Pair22.lowered Pair33Four.lowered
 simp only [scalar_leg,rpow_one]
 have H(x:E4):Kraw 2 X.1 X.2 x=(Kraw 1 X.1 X.2 x)^2:=by simp [Kraw,rpow_two]
 rw [H,H];unfold p;ring
lemma scale_terms(n:ℕ)(a b c e:E4)(X:Point 4):
 u (coord 0 a) (coord 0 b) (coord X.1 X.2)*(terms n).bulks (low1 n) a b c e X=(terms n).bulks (low2 n) a b c e X:=by
 simp [Pair22.Combination.bulks,terms,Fin.sum_univ_succ,Pair22.Term.bulk,markedDensity]
 have H:=scale_density n a b c e X
 linear_combination (p n/4*(-markFactor .ac a b c e X+markFactor .ae a b c e X+markFactor .bc a b c e X-markFactor .be a b c e X))*H

lemma real_density(n:ℕ)(a b c e:E4){X:Point 4}(hz:0<X.1):
 density33 n a b c e X=(dist a b^4)⁻¹*(terms n).bulks (low1 n) a b c e X+
 (dist a b^2)⁻¹*(terms n).bulks (low2 n) a b c e X:=by
 have E:density33 n a b c e X=factor (coord 0 a) (coord 0 b) (coord X.1 X.2)*Pair22.vectorDensity (n+1) a b c e X:=by
  unfold density33 Pair22.vectorDensity trueVector A inner5
  have C (i:I):currentP (n+1) (coord 0 c) (coord 0 e) (coord X.1 X.2) i * (factor (coord 0 a) (coord 0 b) (coord X.1 X.2)*potential (coord 0 a) (coord 0 b) (coord X.1 X.2) i)=factor (coord 0 a) (coord 0 b) (coord X.1 X.2)*(currentP (n+1) (coord 0 c) (coord 0 e) (coord X.1 X.2) i*potential (coord 0 a) (coord 0 b) (coord X.1 X.2) i):=by ring
  simp_rw [C,←Finset.mul_sum];ring
 rw [E,Pair22.actual_vector_sum _ _ _ _ _ hz]
 have H:(Pair22.vectorTerms (n+1)).bulks (Pair22.wN (n+1)) a b c e X=2*(terms n).bulks (low1 n) a b c e X:=by
  simp [Pair22.Combination.bulks,Pair22.vectorTerms,terms,low1,p,Fin.sum_univ_succ,Pair22.Term.bulk];ring
 rw [H];unfold factor;rw [qcoord];norm_num
 rw [show dist a b^4=(dist a b^2)^2 by ring,←scale_terms]
 ring

theorem actual_vertex(n:ℕ){a b c e:E4}(h:separated a b c e):
 Integrable (density33 n a b c e) (halfSpace 4) ∧
 (∫X,density33 n a b c e X ∂halfSpace 4)=
 externalScale (raised (low2 n) .ab) (orderedSix h)*
 ((terms n).shapes (low1 n) (orderedSix h).crossU (orderedSix h).crossV+
 (terms n).shapes (low2 n) (orderedSix h).crossU (orderedSix h).crossV):=by
 let S:=orderedSix h
 have hP:3≤p n:=by unfold p pval;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
 have H1:Integrable (density (low1 n) a b c e) (halfSpace 4):=Pair22.lowered_L1 (show 2≤p n by linarith) h
 have H2:Integrable (density (low2 n) a b c e) (halfSpace 4):=Pair33Four.lowered_L1 hP h
 have L1:=(terms n).position_sum (low1 n) h H1
 have L2:=(terms n).position_sum (low2 n) h H2
 have EQ:∀ᵐ X:Point 4 ∂halfSpace 4,density33 n a b c e X=(dist a b^4)⁻¹*(terms n).bulks (low1 n) a b c e X+(dist a b^2)⁻¹*(terms n).bulks (low2 n) a b c e X:=Derivative.positive_height.mono (fun X hz=>real_density n a b c e hz)
 refine ⟨((L1.1.const_mul _).add (L2.1.const_mul _)).congr (EQ.mono fun _ H=>H.symm),?_⟩
 rw [integral_congr_ae EQ,integral_add (L1.1.const_mul _) (L2.1.const_mul _),integral_const_mul,integral_const_mul,L1.2,L2.2]
 have Eq:raised (low1 n) .ab=low2 n:=by unfold low1 low2 Pair22.wN Pair22.lowered Pair33Four.lowered p raised;norm_num [Edge.incA,Edge.incB,Edge.incC,Edge.incE]
 have H:externalScale (low1 n) S/S.ab=externalScale (low2 n) S:=by rw [Mixed.external_lowered,Eq]
 have K:externalScale (low2 n) S/S.ab=externalScale (raised (low2 n) .ab) S:=Mixed.external_lowered (low2 n) S
 change _=externalScale (raised (low2 n) .ab) S*_
 have D:S.ab=dist a b^2:=rfl
 have H':externalScale (low1 n) S/(dist a b^4)=externalScale (raised (low2 n) .ab) S:=by rw [show dist a b^4=(dist a b^2)^2 by ring,←D,pow_two,←div_div,H,K]
 have K':externalScale (low2 n) S/(dist a b^2)=externalScale (raised (low2 n) .ab) S:=by rw [←D,K]
 rw [show (dist a b^4)⁻¹*(externalScale (low1 n) S*(terms n).shapes (low1 n) S.crossU S.crossV)=
   (externalScale (low1 n) S/(dist a b^4))*((terms n).shapes (low1 n) S.crossU S.crossV) by ring,H',
 show (dist a b^2)⁻¹*(externalScale (low2 n) S*(terms n).shapes (low2 n) S.crossU S.crossV)=
   (externalScale (low2 n) S/(dist a b^2))*((terms n).shapes (low2 n) S.crossU S.crossV) by ring,K'];ring

#print axioms real_density
#print axioms actual_vertex
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Vector
