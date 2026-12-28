import AdS5CFT4.Protected.MixedQuarticTensor
import AdS5CFT4.Protected.MixedEqualPairSpinProfile

/-! The actual two- and zero-derivative quartic 22pp action after
the independent Appendix E coupling reduction. Each external
scalar is represented by the genuine bulk-to-boundary kernel and
the differentiated legs by actual five-dimensional frame gradients.
No four-derivative term is supplied here because the source reduction
has already used on-shell integration by parts; deriving that reduction
from unreduced ten-dimensional dynamics remains a separate input. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22.Quartic
open Real MeasureTheory Set Filter Mellin
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.Graviton.MixedTensor (pval G₂ Gₚ dot_G₂ dot_Gₚ)
open AdS5CFT4.Protected.Witten.VectorExchange (inner5 coord coord0 gradient_dot scalar_leg)
open AdS5CFT4.Protected.MixedQuartic (RankTwo RankP derivativeCoupling potentialCoupling)

def w(n:ℕ):Weights:=raised (wN n) .ab
lemma base_L1(n:ℕ){a b c e:E4}(h:separated a b c e):Integrable (density (w n) a b c e) (halfSpace 4):=
 actual_raised_L1 (wN n) .ab h (lowered_L1 (by unfold pval;linarith [Nat.cast_nonneg (α:=ℝ) n]) h)

def scalarMultiplier(n:ℕ)(a b c e:E4)(X:Point 4):ℝ:=Kraw 2 X.1 X.2 a*Kraw 2 X.1 X.2 b*Kraw (pval n) X.1 X.2 c*Kraw (pval n) X.1 X.2 e
def actualGrad(n:ℕ)(b e:E4)(X:Point 4):ℝ:=
 inner5 (G₂ (coord 0 b) (coord X.1 X.2)) (Gₚ n (coord 0 e) (coord X.1 X.2))
def labelled(n:ℕ)(L M:ℝ)(a b c e:E4)(X:Point 4):ℝ:=X.1^(-(5:ℝ))*
 (L*Kraw 2 X.1 X.2 a*Kraw (pval n) X.1 X.2 c*actualGrad n b e X+M*scalarMultiplier n a b c e X)
lemma scalar_read(n:ℕ)(a b c e:E4)(X:Point 4):X.1^(-(5:ℝ))*scalarMultiplier n a b c e X=density (w n) a b c e X:=by
 unfold scalarMultiplier density w wN lowered raised Edge.incA Edge.incB Edge.incC Edge.incE
 norm_num;ring

lemma grad_read(n:ℕ)(a b c e:E4){X:Point 4}(hz:0<X.1):
 actualGrad n b e X=2*pval n*Kraw 2 X.1 X.2 b*Kraw (pval n) X.1 X.2 e*(1-2*markFactor .be a b c e X):=by
 unfold actualGrad
 have hb:=coord0 0 b;have he:=coord0 0 e
 rw [dot_Gₚ n _ hz he,Witten.Graviton.dot_comm (G₂ (coord 0 b) (coord X.1 X.2)) (Witten.VectorExchange.v (coord X.1 X.2) (coord 0 e)),
 dot_G₂ _ hz hb,Witten.Graviton.dot_comm (Witten.VectorExchange.v (coord X.1 X.2) (coord 0 e)) (Witten.VectorExchange.v (coord X.1 X.2) (coord 0 b)),gradient_dot hz hb he]
 have E:=mark_read .be a b c e X
 simp only [pointPair] at E
 unfold Witten.Graviton.mark Witten.Graviton.S at E
 rw [←E]
 simp only [scalar_leg]
 have K(x:E4):Kraw 1 X.1 X.2 x^(n+2)=Kraw (pval n) X.1 X.2 x:=by
  unfold Kraw pval;rw [rpow_one,←rpow_natCast];push_cast;rfl
 have J:Kraw 1 X.1 X.2 b^2=Kraw 2 X.1 X.2 b:=by unfold Kraw;rw [rpow_one,rpow_two]
 rw [K,J];ring

theorem actual_labelled(n:ℕ)(L M:ℝ)(a b c e:E4){X:Point 4}(hz:0<X.1):
 labelled n L M a b c e X=(2*pval n*L+M)*density (w n) a b c e X-4*pval n*L*markedDensity (w n) .be a b c e X:=by
 unfold labelled;rw [grad_read n a b c e hz]
 unfold markedDensity;rw [←scalar_read]
 unfold scalarMultiplier;ring

def sourceLabelled(n:ℕ)(A B:RankTwo ℝ)(P Q:RankP ℝ n)(a b c e:E4)(X:Point 4):ℝ:=
 labelled n (derivativeCoupling n A B P Q) (potentialCoupling (pval n) A B P Q) a b c e X

-- actual four labelled insertions for two distinct towers (p>2).
-- No equality of the four polarization tensors is required here.
structure Coefficients where
 L00:ℝ
 L10:ℝ
 L01:ℝ
 L11:ℝ
 M00:ℝ
 M10:ℝ
 M01:ℝ
 M11:ℝ
def Coefficients.fromTensors(n:ℕ)(A B:RankTwo ℝ)(P Q:RankP ℝ n):Coefficients:=⟨
 derivativeCoupling n A B P Q,derivativeCoupling n B A P Q,derivativeCoupling n A B Q P,derivativeCoupling n B A Q P,
 potentialCoupling (pval n) A B P Q,potentialCoupling (pval n) B A P Q,potentialCoupling (pval n) A B Q P,potentialCoupling (pval n) B A Q P⟩
def full(n:ℕ)(r:Coefficients)(a b c e:E4)(X:Point 4):ℝ:=
 labelled n r.L00 r.M00 a b c e X+labelled n r.L10 r.M10 b a c e X+
 labelled n r.L01 r.M01 a b e c X+labelled n r.L11 r.M11 b a e c X
def baseCoeff(n:ℕ)(r:Coefficients):ℝ:=2*pval n*(r.L00+r.L10+r.L01+r.L11)+r.M00+r.M10+r.M01+r.M11
def marks(n:ℕ)(r:Coefficients):Combination 4:=⟨![.single .be,.single .ae,.single .bc,.single .ac],
 ![-4*pval n*r.L00,-4*pval n*r.L10,-4*pval n*r.L01,-4*pval n*r.L11]⟩

lemma density_swap_left(n:ℕ)(a b c e:E4)(X:Point 4):density (w n) b a c e X=density (w n) a b c e X:=by
 rw [←scalar_read,←scalar_read];unfold scalarMultiplier;ring
lemma density_swap_right(n:ℕ)(a b c e:E4)(X:Point 4):density (w n) a b e c X=density (w n) a b c e X:=by
 rw [←scalar_read,←scalar_read];unfold scalarMultiplier;ring
theorem actual_full(n:ℕ)(r:Coefficients)(a b c e:E4){X:Point 4}(hz:0<X.1):
 full n r a b c e X=baseCoeff n r*density (w n) a b c e X+(marks n r).bulks (w n) a b c e X:=by
 unfold full
 rw [actual_labelled n r.L00 r.M00 a b c e hz,actual_labelled n r.L10 r.M10 b a c e hz,
     actual_labelled n r.L01 r.M01 a b e c hz,actual_labelled n r.L11 r.M11 b a e c hz]
 simp only [marks,Combination.bulks,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Term.bulk]
 unfold markedDensity markFactor pointPair baseCoeff
 simp only [density_swap_left n a b c e X,density_swap_left n a b e c X,density_swap_right n a b c e X]
 ring
#print axioms actual_labelled
#print axioms actual_full
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22.Quartic
