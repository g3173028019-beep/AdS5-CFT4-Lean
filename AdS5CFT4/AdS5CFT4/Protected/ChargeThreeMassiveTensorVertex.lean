import AdS5CFT4.Protected.ChargeThreeMassiveTensorBoundary
import AdS5CFT4.Protected.ChargeThreeGravitonVertex

/-! Selected massive Δ=6 spin-two (33)(33) original second vertex.
The AF action's scalar pair trace coefficient is shifted by −m²/2
in the pair Lagrangian. At p=3 this precisely cancels the old
off-shell single-ab mark; all five double-mark contributions remain.
The actual FP solution, not the massless residue, is contracted
with this distinct source. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Tensor.Massive
open Real MeasureTheory Set Filter Mellin Finset
open Witten.VectorExchange Witten.Graviton
open Witten.Graviton.Three (c2 f rank)
open Witten.Graviton.Three.Massive (response6 response6_read)
open Witten.Graviton.EqualPair (matterP pairP trueTensor)
open Witten.Graviton.MixedTensor (pval)
open Pair33Vector (low2)

def matter6(c e x:P)(i j:I):ℝ:=matterP 1 c e x i j+6*del i j*pairP 1 c e x
def contraction6(a b c e x:P):ℝ:=∑i:I,∑j:I,response6 a b x i j*matter6 c e x i j

lemma actual_contraction6{a b c e x:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(ab:Q a b≠0):
 contraction6 a b c e x=9*S a b x/10*trueTensor 1 a b c e x-
 36/5*S a b x^3*pairP 1 c e x:=by
 have E(i j:I):response6 a b x i j*matter6 c e x i j=
 9*S a b x/10*(metric a b x i j*matterP 1 c e x i j)+
 c2 a b*f a b x*6*pairP 1 c e x*(Witten.Graviton.D a b x i*Witten.Graviton.D a b x j*del i j):=by
  rw [response6_read];unfold matter6 metric H c2 f
  field_simp [ab]
  ring
 unfold contraction6 trueTensor
 simp_rw [E,Finset.sum_add_distrib,←Finset.mul_sum]
 have W:(∑i:I,∑j:I,Witten.Graviton.D a b x i*Witten.Graviton.D a b x j*del i j)=inner5 (Witten.Graviton.D a b x) (Witten.Graviton.D a b x):=by
  have Z(i:I):(∑j:I,Witten.Graviton.D a b x i*Witten.Graviton.D a b x j*del i j)=Witten.Graviton.D a b x i*Witten.Graviton.D a b x i:=by
   rw [sum_eq_single i]
   · simp
   · intro j hj h;simp [del,Ne.symm h]
   · simp
  simp_rw [Z]
  rfl
 rw [W,DD hz ha hb]
 unfold c2 f C
 field_simp [ab]
 ring

def density6(a b c e:E4)(X:Point 4):ℝ:=X.1^(-(5:ℝ))*contraction6 (coord 0 a) (coord 0 b) (coord 0 c) (coord 0 e) (coord X.1 X.2)
def massiveTerms:Pair22.Combination 5:=
 ⟨![.double .bc .be,.double .bc .ae,.double .ac .be,.double .ac .ae,.double .ab .ce],![-108/5,108/5,108/5,-108/5,-108/5]⟩

theorem actual_massive_density{a b c e:E4}(ab:a≠b){X:Point 4}(hz:0<X.1):
 density6 a b c e X=(dist a b^2)⁻¹*massiveTerms.bulks (low2 0) a b c e X:=by
 have AB:Q (coord 0 a) (coord 0 b)≠0:=by rw [qcoord];simp [(dist_pos.mpr ab).ne']
 have R:=Pair22.tensor_actual 1 a b c e hz
 have E:S (coord 0 a) (coord 0 b) (coord X.1 X.2)*density (Pair33Vector.low1 0) a b c e X=density (low2 0) a b c e X:=Pair33Vector.scale_density 0 a b c e X
 have H:X.1^(-(5:ℝ))*S (coord 0 a) (coord 0 b) (coord X.1 X.2)^2*pairP 1 (coord 0 c) (coord 0 e) (coord X.1 X.2)=density (low2 0) a b c e X:=by
  calc _=S (coord 0 a) (coord 0 b) (coord X.1 X.2)*(X.1^(-(5:ℝ))*(S (coord 0 a) (coord 0 b) (coord X.1 X.2)*pairP 1 (coord 0 c) (coord 0 e) (coord X.1 X.2))):=by ring
       _=_:=by rw [Pair22.original_base];exact E
 have V:X.1^(-(5:ℝ))*trueTensor 1 (coord 0 a) (coord 0 b) (coord 0 c) (coord 0 e) (coord X.1 X.2)=Pair22.tensorDensity 1 a b c e X:=rfl
 have M:Q (coord 0 a) (coord 0 b)*S (coord 0 a) (coord 0 b) (coord X.1 X.2)=markFactor .ab a b c e X:=Pair22.mark_read .ab a b c e X
 rw [qcoord] at M
 norm_num at M
 unfold density6
 rw [actual_contraction6 hz (coord0 0 a) (coord0 0 b) AB]
 have Q:X.1^(-(5:ℝ))*(9*S (coord 0 a) (coord 0 b) (coord X.1 X.2)/10*
 trueTensor 1 (coord 0 a) (coord 0 b) (coord 0 c) (coord 0 e) (coord X.1 X.2)-
 36/5*S (coord 0 a) (coord 0 b) (coord X.1 X.2)^3*pairP 1 (coord 0 c) (coord 0 e) (coord X.1 X.2))=
 9/10*S (coord 0 a) (coord 0 b) (coord X.1 X.2)*Pair22.tensorDensity 1 a b c e X-
 36/5*S (coord 0 a) (coord 0 b) (coord X.1 X.2)*density (low2 0) a b c e X:=by rw [←V,←H];ring
 have scaleOld:S (coord 0 a) (coord 0 b) (coord X.1 X.2)*(Pair22.tensorTerms 1).bulks (Pair33Vector.low1 0) a b c e X=
  (Pair22.tensorTerms 1).bulks (low2 0) a b c e X:=by
  simp [Pair22.tensorTerms,Pair22.Combination.bulks,Pair22.Term.bulk,Fin.sum_univ_succ,markedDensity,doubleDensity,pval]
  linear_combination (-24*(markFactor .bc a b c e X*markFactor .be a b c e X-
   markFactor .bc a b c e X*markFactor .ae a b c e X-
   markFactor .ac a b c e X*markFactor .be a b c e X+
   markFactor .ac a b c e X*markFactor .ae a b c e X+
   markFactor .ab a b c e X*markFactor .ce a b c e X)+8*markFactor .ab a b c e X)*E
 have Hterms:massiveTerms.bulks (low2 0) a b c e X=9/10*(Pair22.tensorTerms 1).bulks (low2 0) a b c e X-
  36/5*markedDensity (low2 0) .ab a b c e X:=by
  simp [massiveTerms,Pair22.tensorTerms,Pair22.Combination.bulks,Pair22.Term.bulk,Fin.sum_univ_succ,markedDensity,doubleDensity,pval]
  ring
 rw [Q,Pair22.actual_tensor_sum _ _ _ _ _ hz,Hterms,←scaleOld]
 rw [show Pair33Vector.low1 0=Pair22.wN 1 by rfl]
 unfold markedDensity
 rw [←M]
 field_simp [(dist_pos.mpr ab).ne']

#print axioms actual_contraction6
#print axioms actual_massive_density
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Tensor.Massive
