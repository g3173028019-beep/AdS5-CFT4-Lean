import AdS5CFT4.Protected.ChargeThreeGravitonEquation
import AdS5CFT4.Protected.ChargeThreeVectorVertex

/-! The actual weight-three massless graviton exchange vertex, contracted
with all five components of the arbitrary weight-p minimally coupled
scalar stress tensor. The conformal correction contributes a new
zero-mark contact term and a ce single mark. All terms are retained. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Tensor
open Real MeasureTheory Set Filter Mellin Finset
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open Witten.VectorExchange (P I coord coord0 qcoord scalar_leg inner5 potential del)
open Witten.Graviton (S D H metric)
open Witten.Graviton.Three (response33 response_components)
open Witten.Graviton.EqualPair (matterP pairP trueTensor)
open Witten.Graviton.MixedTensor (pval Gₚ dot_Gₚ)
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Vector (low1 low2)

def trueTensor33(n:ℕ)(a b c e x:P):ℝ:=∑i:I,∑ j:I,response33 a b x i j*matterP (n+1) c e x i j

def traceStress(n:ℕ)(c e x:P):ℝ:=∑ i:I,∑ j:I,del i j*matterP (n+1) c e x i j
lemma trace_value(n:ℕ){c e x:P}(hz:0<x 0)(hc:c 0=0)(he:e 0=0):
 traceStress n c e x=pairP (n+1) c e x*((-8*(Pair33Vector.p n)^2+20*Pair33Vector.p n)+6*(Pair33Vector.p n)^2*Witten.Graviton.mark c e x):=by
 have E(i j:I):del i j*matterP (n+1) c e x i j=(if i=j then matterP (n+1) c e x i i else 0):=by by_cases h:i=j <;>simp [del,h]
 unfold traceStress;simp_rw [E];simp
 unfold matterP;have K(i:I):Gₚ (n+1) c x i*Gₚ (n+1) e x i+Gₚ (n+1) e x i*Gₚ (n+1) c x i=2*(Gₚ (n+1) c x i*Gₚ (n+1) e x i):=by ring
 simp only [K,Witten.VectorExchange.del_self,mul_one,Finset.sum_sub_distrib,←Finset.mul_sum]
 rw [one_mul]
 change 2*inner5 (Gₚ (n+1) c x) (Gₚ (n+1) e x)-(∑ _:I,Witten.Graviton.EqualPair.lagP (n+1) c e x)=_
 rw [Witten.Graviton.EqualPair.lag_eval (n+1) hz hc he,dot_Gₚ (n+1) _ hz he,Witten.Graviton.dot_comm (Gₚ (n+1) c x) _,dot_Gₚ (n+1) _ hz hc,Witten.Graviton.dot_comm (Witten.VectorExchange.v x e) (Witten.VectorExchange.v x c),Witten.VectorExchange.gradient_dot hz hc he]
 unfold Pair33Vector.p Witten.Graviton.mark S pairP pval;norm_num;ring

lemma actual_components(n:ℕ){a b c e x:P}(ab:Witten.VectorExchange.Q a b≠0):
 trueTensor33 n a b c e x=(3/(4*Witten.VectorExchange.Q a b)+9*S a b x/10)*trueTensor (n+1) a b c e x+
 S a b x^2/(5*Witten.VectorExchange.Q a b)*traceStress n c e x:=by
 have E(i j:I):response33 a b x i j*matterP (n+1) c e x i j=
 (3/(4*Witten.VectorExchange.Q a b)+9*S a b x/10)*(metric a b x i j*matterP (n+1) c e x i j)+
 S a b x^2/(5*Witten.VectorExchange.Q a b)*(del i j*matterP (n+1) c e x i j):=by
  rw [response_components _ _ _ ab];unfold metric H;field_simp [ab] <;>ring
 unfold trueTensor33 trueTensor traceStress;simp_rw [E,Finset.sum_add_distrib,←Finset.mul_sum]

def density33(n:ℕ)(a b c e:E4)(X:Point 4):ℝ:=X.1^(-(5:ℝ))*trueTensor33 n (coord 0 a) (coord 0 b) (coord 0 c) (coord 0 e) (coord X.1 X.2)

def firstTerms(n:ℕ):Pair22.Combination 6:=
 ⟨(Pair22.tensorTerms (n+1)).term,fun i=>3/4*(Pair22.tensorTerms (n+1)).coeff i⟩
def secondTerms(n:ℕ):Pair22.Combination 7:=
 ⟨![.double .bc .be,.double .bc .ae,.double .ac .be,.double .ac .ae,.double .ab .ce,.single .ab,.single .ce],
 ![-12*(Pair33Vector.p n)^2/5,12*(Pair33Vector.p n)^2/5,12*(Pair33Vector.p n)^2/5,-12*(Pair33Vector.p n)^2/5,-12*(Pair33Vector.p n)^2/5,12*Pair33Vector.p n*(Pair33Vector.p n-2)/5,6*(Pair33Vector.p n)^2/5]⟩
def noMark(n:ℕ):ℝ:=(-8*(Pair33Vector.p n)^2+20*Pair33Vector.p n)/5

theorem actual_density(n:ℕ){a b c e:E4}(ab:a≠b){X:Point 4}(hz:0<X.1):
 density33 n a b c e X=(dist a b^4)⁻¹*(firstTerms n).bulks (low1 n) a b c e X+
 (dist a b^2)⁻¹*((secondTerms n).bulks (low2 n) a b c e X+noMark n*density (low2 n) a b c e X):=by
 have AB:Witten.VectorExchange.Q (coord 0 a) (coord 0 b)≠0:=by rw [qcoord];simp [(dist_pos.mpr ab).ne']
 unfold density33
 rw [actual_components n AB,trace_value n hz (coord0 0 c) (coord0 0 e),qcoord]
 norm_num
 have H1:=Pair22.original_base (n+1) a b c e X
 have E:S (coord 0 a) (coord 0 b) (coord X.1 X.2)*density (low1 n) a b c e X=density (low2 n) a b c e X:=Pair33Vector.scale_density n a b c e X
 have H: X.1^(-(5:ℝ))*S (coord 0 a) (coord 0 b) (coord X.1 X.2)^2*pairP (n+1) (coord 0 c) (coord 0 e) (coord X.1 X.2)=density (low2 n) a b c e X:=by
  calc _=S (coord 0 a) (coord 0 b) (coord X.1 X.2)*(X.1^(-(5:ℝ))*(S (coord 0 a) (coord 0 b) (coord X.1 X.2)*pairP (n+1) (coord 0 c) (coord 0 e) (coord X.1 X.2))):=by ring
       _=_:=by rw [H1];exact E
 have V: X.1^(-(5:ℝ))*trueTensor (n+1) (coord 0 a) (coord 0 b) (coord 0 c) (coord 0 e) (coord X.1 X.2)=Pair22.tensorDensity (n+1) a b c e X:=rfl
 have C':Witten.Graviton.mark (coord 0 c) (coord 0 e) (coord X.1 X.2)=markFactor .ce a b c e X:=Pair22.mark_read .ce a b c e X
 rw [C']
 rw [show dist a b^4=(dist a b^2)^2 by ring]
 have R:=Pair22.actual_tensor_sum (n+1) a b c e hz
 have G:(firstTerms n).bulks (low1 n) a b c e X=3/4*(Pair22.tensorTerms (n+1)).bulks (low1 n) a b c e X:=by
  unfold firstTerms Pair22.Combination.bulks;simp_rw [mul_assoc,←Finset.mul_sum]
 have scaleOld:S (coord 0 a) (coord 0 b) (coord X.1 X.2)*(Pair22.tensorTerms (n+1)).bulks (low1 n) a b c e X=(Pair22.tensorTerms (n+1)).bulks (low2 n) a b c e X:=by
  simp [Pair22.tensorTerms,Pair22.Combination.bulks,Pair22.Term.bulk,Fin.sum_univ_succ,markedDensity,doubleDensity]
  change _=_ at E
  linear_combination (-8*(pval (n+1))^2/3*(markFactor .bc a b c e X*markFactor .be a b c e X-markFactor .bc a b c e X*markFactor .ae a b c e X-markFactor .ac a b c e X*markFactor .be a b c e X+markFactor .ac a b c e X*markFactor .ae a b c e X+markFactor .ab a b c e X*markFactor .ce a b c e X)+8*pval (n+1)*((n:ℝ)+1)/3*markFactor .ab a b c e X)*E
 have J:(secondTerms n).bulks (low2 n) a b c e X+noMark n*density (low2 n) a b c e X=9/10*(Pair22.tensorTerms (n+1)).bulks (low2 n) a b c e X+
 density (low2 n) a b c e X*(((-8*(Pair33Vector.p n)^2+20*Pair33Vector.p n)+6*(Pair33Vector.p n)^2*markFactor .ce a b c e X)/5):=by
  simp [secondTerms,Pair22.tensorTerms,Pair22.Combination.bulks,Pair22.Term.bulk,Fin.sum_univ_succ,markedDensity,doubleDensity,noMark,Pair33Vector.p,pval];ring
 rw [G,J,←scaleOld,←H]
 change _=_ at R
 rw [show (Pair22.tensorTerms (n+1)).bulks (low1 n) a b c e X=_ from (show (Pair22.tensorTerms (n+1)).bulks (Pair22.wN (n+1)) a b c e X=dist a b^2*Pair22.tensorDensity (n+1) a b c e X by rw [R];field_simp [(dist_pos.mpr ab).ne'])]
 unfold Pair22.tensorDensity
 norm_num [Real.rpow_neg (by positivity:X.1≥0),Real.rpow_natCast]
 field_simp [(dist_pos.mpr ab).ne',hz.ne'];ring

#print axioms actual_density
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Tensor
