import AdS5CFT4.Protected.MixedEqualPairSpinDensity
import AdS5CFT4.Protected.UnequalMixedTransform

/-! Finite, true marked D profiles of the independent mixed equal-pair
massless spin-one/spin-two exchange. A single generic finite sum lemma
handles both the bulk position integration and its Mellin transform,
so the trace single mark is retained along with the five tensor marks.
-/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22
open Real MeasureTheory Set Filter Mellin Finset
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.Graviton.MixedTensor (pval)

inductive Term | single (i:Edge) | double (i j:Edge)
namespace Term
def bulk(w:Weights)(a b c e:E4):Term→Point 4→ℝ
 | .single i=>markedDensity w i a b c e
 | .double i j=>doubleDensity w i j a b c e
def shape(w:Weights):Term→ℝ→ℝ→ℝ
 | .single i=>fun U V=>amplitudeScale (raised w i)*markedProfile w i U V
 | .double i j=>fun U V=>amplitudeScale (raised (raised w i) j)*doubleProfile w i j U V
def relative(b:RealStrip):Term→ℝ
 | .single i=>Mixed.relSingle b i
 | .double i j=>Mixed.relDouble b i j

lemma bulk_L1(w:Weights)(a b c e:E4)(t:Term)(h:Integrable (density w a b c e) (halfSpace 4)):
 Integrable (t.bulk w a b c e) (halfSpace 4):=by cases t with
 | single i=>exact actual_mark_L1 w i a b c e h
 | double i j=>exact double_L1 w i j a b c e h

lemma actual_position(w:Weights)(t:Term){a b c e:E4}(h:separated a b c e)(hl:Integrable (density w a b c e) (halfSpace 4)):
 let s:=orderedSix h
 (∫X,t.bulk w a b c e X ∂halfSpace 4)=externalScale w s*t.shape w s.crossU s.crossV:=by
 dsimp only
 cases t with
 | single i=>simp only [bulk,shape];rw [actual_marked_integral w i h hl];ring
 | double i j=>simp only [bulk,shape];rw [actual_double_marked_integral w i j h hl];ring
lemma weight_L1(b:RealStrip)(t:Term):Integrable (Mixed.weighted b (t.shape b.w)) pairs:=by
 cases t with
 | single i=>
   apply ((Mixed.weighted_mark_L1 b i).const_mul (amplitudeScale (raised b.w i))).congr
   exact Eventually.of_forall fun uv=>by unfold Mixed.weighted shape;ring
 | double i j=>
   apply ((Mixed.weighted_double_L1 b i j).const_mul (amplitudeScale (raised (raised b.w i) j))).congr
   exact Eventually.of_forall fun uv=>by unfold Mixed.weighted shape;ring
lemma actual_transform(b:RealStrip)(t:Term):
 (∫uv,Mixed.weighted b (t.shape b.w) uv ∂pairs)=gammaSix (rise b .ab)*t.relative b:=by
 cases t with
 | single i=>
   simp only [shape,relative,Mixed.relSingle,Mixed.weighted]
   rw [show (fun uv:Pair=>uv.1^(b.s-1)*uv.2^(b.t-1)*(amplitudeScale (raised b.w i)*markedProfile b.w i uv.1 uv.2))=
     (fun uv=>amplitudeScale (raised b.w i)*(uv.1^(b.s-1)*uv.2^(b.t-1)*markedProfile b.w i uv.1 uv.2)) by ext uv;ring,integral_const_mul]
   change _=gammaSix (rise b .ab)*(amplitudeScale (raised b.w i)*markedTransform b i/gammaSix (rise b .ab))
   field_simp [(gammaSix_pos (rise b .ab)).ne']
   rfl
 | double i j=>
   simp only [shape,relative,Mixed.relDouble,Mixed.weighted]
   rw [show (fun uv:Pair=>uv.1^(b.s-1)*uv.2^(b.t-1)*(amplitudeScale (raised (raised b.w i) j)*doubleProfile b.w i j uv.1 uv.2))=
     (fun uv=>amplitudeScale (raised (raised b.w i) j)*(uv.1^(b.s-1)*uv.2^(b.t-1)*doubleProfile b.w i j uv.1 uv.2)) by ext uv;ring,integral_const_mul]
   change _=gammaSix (rise b .ab)*(amplitudeScale (raised (raised b.w i) j)*doubleTransform b i j/gammaSix (rise b .ab))
   field_simp [(gammaSix_pos (rise b .ab)).ne']
   rfl
end Term

structure Combination (k:ℕ) where
 term:Fin k→Term
 coeff:Fin k→ℝ
namespace Combination
def bulks {k:ℕ}(g:Combination k)(w:Weights)(a b c e:E4)(X:Point 4):ℝ:=∑i,g.coeff i*(g.term i).bulk w a b c e X
def shapes {k:ℕ}(g:Combination k)(w:Weights)(U V:ℝ):ℝ:=∑i,g.coeff i*(g.term i).shape w U V
def relative {k:ℕ}(g:Combination k)(b:RealStrip):ℝ:=∑i,g.coeff i*(g.term i).relative b
theorem position_sum{k:ℕ}(g:Combination k)(w:Weights){a b c e:E4}(h:separated a b c e)(hL:Integrable (density w a b c e) (halfSpace 4)):
 let s:=orderedSix h
 Integrable (g.bulks w a b c e) (halfSpace 4) ∧
 (∫X,g.bulks w a b c e X ∂halfSpace 4)=externalScale w s*g.shapes w s.crossU s.crossV:=by
 dsimp only
 have I(i:Fin k):Integrable (fun X=>g.coeff i*(g.term i).bulk w a b c e X) (halfSpace 4):=((g.term i).bulk_L1 w a b c e hL).const_mul _
 unfold bulks shapes
 constructor
 · exact integrable_finsetSum univ (fun i _=>I i)
 · rw [integral_finsetSum univ (fun i _=>I i)]
   simp_rw [integral_const_mul,Term.actual_position w _ h hL,Finset.mul_sum]
   apply sum_congr rfl;intro i hi;ring
theorem transform_sum{k:ℕ}(g:Combination k)(b:RealStrip):
 Integrable (Mixed.weighted b (g.shapes b.w)) pairs ∧
 (∫uv,Mixed.weighted b (g.shapes b.w) uv ∂pairs)=gammaSix (rise b .ab)*g.relative b:=by
 have I(i:Fin k):Integrable (fun uv=>g.coeff i*Mixed.weighted b ((g.term i).shape b.w) uv) pairs:=((g.term i).weight_L1 b).const_mul _
 have E(uv:Pair):Mixed.weighted b (g.shapes b.w) uv=∑i,g.coeff i*Mixed.weighted b ((g.term i).shape b.w) uv:=by
   unfold Mixed.weighted shapes;rw [Finset.mul_sum];apply sum_congr rfl;intro i hi;ring
 constructor
 · exact (integrable_finsetSum univ (fun i _=>I i)).congr (Eventually.of_forall fun uv=>(E uv).symm)
 · simp_rw [E];rw [integral_finsetSum univ (fun i _=>I i)]
   simp_rw [integral_const_mul,Term.actual_transform]
   unfold relative;rw [Finset.mul_sum];apply sum_congr rfl;intro i hi;ring
end Combination

def vectorTerms(n:ℕ):Combination 4:=
 ⟨![.single .ac,.single .ae,.single .bc,.single .be],![-pval n/2,pval n/2,pval n/2,-pval n/2]⟩
def tensorTerms(n:ℕ):Combination 6:=
 ⟨![.double .bc .be,.double .bc .ae,.double .ac .be,.double .ac .ae,.double .ab .ce,.single .ab],
   ![-8*(pval n)^2/3,8*(pval n)^2/3,8*(pval n)^2/3,-8*(pval n)^2/3,-8*(pval n)^2/3,8*pval n*(pval n-2)/3]⟩
lemma actual_vector_sum(n:ℕ)(a b c e:E4){X:Point 4}(hz:0<X.1):
 vectorDensity n a b c e X=(dist a b^2)⁻¹*(vectorTerms n).bulks (wN n) a b c e X:=by
 rw [vector_actual n a b c e hz]
 simp [vectorTerms,Combination.bulks,Fin.sum_univ_succ,Term.bulk,div_eq_mul_inv,mul_inv_rev]
 ring
lemma actual_tensor_sum(n:ℕ)(a b c e:E4){X:Point 4}(hz:0<X.1):
 tensorDensity n a b c e X=(dist a b^2)⁻¹*(tensorTerms n).bulks (wN n) a b c e X:=by
 rw [tensor_actual n a b c e hz]
 simp [tensorTerms,Combination.bulks,Fin.sum_univ_succ,Term.bulk,div_eq_mul_inv,mul_inv_rev]
 ring

theorem physical_position_of{k:ℕ}(n:ℕ)(g:Combination k){a b c e:E4}(h:separated a b c e)(f:Point 4→ℝ)
 (hf:∀X:Point 4,0<X.1→f X=(dist a b^2)⁻¹*g.bulks (wN n) a b c e X):
 let s:=orderedSix h
 Integrable f (halfSpace 4) ∧ (∫X,f X ∂halfSpace 4)=externalScale (raised (wN n) .ab) s*g.shapes (wN n) s.crossU s.crossV:=by
 dsimp only
 have H:=g.position_sum (wN n) h (lowered_L1 (by unfold pval;linarith [Nat.cast_nonneg (α:=ℝ) n]) h)
 have Q:∀ᵐ X:Point 4 ∂halfSpace 4,f X=(dist a b^2)⁻¹*g.bulks (wN n) a b c e X:=
  Derivative.positive_height.mono hf
 refine ⟨(H.1.const_mul (dist a b^2)⁻¹).congr (Q.mono fun _ eq=>eq.symm),?_⟩
 rw [integral_congr_ae Q,integral_const_mul,H.2,←Mixed.external_lowered]
 have E:dist a b^2=(orderedSix h).ab:=rfl
 rw [E];ring

theorem actual_vector_position(n:ℕ){a b c e:E4}(h:separated a b c e):let s:=orderedSix h
 Integrable (vectorDensity n a b c e) (halfSpace 4) ∧
 (∫X,vectorDensity n a b c e X ∂halfSpace 4)=externalScale (raised (wN n) .ab) s*(vectorTerms n).shapes (wN n) s.crossU s.crossV:=
 physical_position_of n (vectorTerms n) h _ (fun X hz=>actual_vector_sum n a b c e hz)
theorem actual_tensor_position(n:ℕ){a b c e:E4}(h:separated a b c e):let s:=orderedSix h
 Integrable (tensorDensity n a b c e) (halfSpace 4) ∧
 (∫X,tensorDensity n a b c e X ∂halfSpace 4)=externalScale (raised (wN n) .ab) s*(tensorTerms n).shapes (wN n) s.crossU s.crossV:=
 physical_position_of n (tensorTerms n) h _ (fun X hz=>actual_tensor_sum n a b c e hz)
#print axioms Combination.position_sum
#print axioms Combination.transform_sum
#print axioms actual_vector_position
#print axioms actual_tensor_position
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22
