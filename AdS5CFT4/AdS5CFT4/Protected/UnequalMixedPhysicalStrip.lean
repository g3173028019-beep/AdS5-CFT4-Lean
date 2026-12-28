import AdS5CFT4.Protected.UnequalFourMarkedDensity
import AdS5CFT4.Protected.MixedTensorMellinRead

/-! A physically ordered (2,p,2,p) exchange chart. The one exchanged
pair AB is lowered to (1,p−1,2,p) in the actually integrated scalar
D-function. The genuine real Mellin variables of the positive
cross-ratio shape are δ_BE and δ_AE; compare them to the convention
of the previously checked vector/tensor MellinRead modules. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Mixed
open Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead

structure PhysicalStrip where
 n:ℕ
 s:ℝ
 t:ℝ
 u:ℝ
 hs:s<(n:ℝ)+2
 ht:t<4
 hu:u<(n:ℝ)+4
 total:s+t+u=2*(n:ℝ)+8
namespace PhysicalStrip
def p(b:PhysicalStrip):ℝ:=(b.n:ℝ)+2
lemma p_ge(b:PhysicalStrip):2≤b.p:=by unfold p;linarith [Nat.cast_nonneg (α:=ℝ) b.n]
lemma hs'(b:PhysicalStrip):b.s<b.p:=b.hs
lemma hu'(b:PhysicalStrip):b.u<b.p+2:=by unfold p;linarith [b.hu]
lemma total'(b:PhysicalStrip):b.s+b.t+b.u=2*b.p+4:=by unfold p;linarith [b.total]
end PhysicalStrip

def baseWeights(n:ℕ):Weights:=⟨1,(n:ℝ)+1,2,(n:ℝ)+2,by norm_num,by positivity,by norm_num,by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
lemma baseD(n:ℕ):(baseWeights n).D=(n:ℝ)+3:=by unfold Weights.D baseWeights;norm_num;ring

def baseStrip(q:PhysicalStrip):RealStrip where
 w:=baseWeights q.n
 s:=dbe q.p q.t
 t:=dae q.p q.u
 hs:=by unfold dbe;linarith [q.p_ge,q.ht]
 ht:=by unfold dae;linarith [q.hu']
 hk:=by unfold baseWeights dbe dae;dsimp;linarith [q.hs',q.total',q.p_ge,show q.p=(q.n:ℝ)+2 from rfl]
 hh:=by rw [baseD];unfold baseWeights dbe dae;dsimp;linarith [q.hs',q.total',show q.p=(q.n:ℝ)+2 from rfl]
 hj:=by rw [baseD];unfold baseWeights dae;dsimp;linarith [q.hu',show q.p=(q.n:ℝ)+2 from rfl]
 hl:=by rw [baseD];unfold baseWeights dbe;dsimp;linarith [q.ht,show q.p=(q.n:ℝ)+2 from rfl]

theorem actual_physical_slots(q:PhysicalStrip):
 delta (baseStrip q) .ab=dab q.p q.s-1 ∧ delta (baseStrip q) .ac=dac q.t ∧
 delta (baseStrip q) .ae=dae q.p q.u ∧ delta (baseStrip q) .bc=dae q.p q.u ∧
 delta (baseStrip q) .be=dbe q.p q.t ∧ delta (baseStrip q) .ce=dab q.p q.s:=by
 unfold delta baseStrip RealStrip.h RealStrip.l RealStrip.j RealStrip.k
 simp only [baseD];unfold baseWeights dab dac dae dbe PhysicalStrip.p
 dsimp
 exact ⟨by linarith [q.total],by ring,trivial,by ring,trivial,by linarith [q.total]⟩

lemma coeff_matches(w:Weights):mellinConstant w=coeff w.a w.b w.c w.e:=by
 unfold mellinConstant Weights.gammaNorm Weights.D coeff
 rw [show (w.a+w.b+w.c+w.e)/2-2=(w.a+w.b+w.c+w.e-4)/2 by ring];ring

def relSingle(b:RealStrip)(e:Edge):ℝ:=amplitudeScale (raised b.w e)*markedTransform b e/gammaSix (rise b .ab)
def relDouble(b:RealStrip)(e1 e2:Edge):ℝ:=amplitudeScale (raised (raised b.w e1) e2)*doubleTransform b e1 e2/gammaSix (rise b .ab)
lemma actual_rel_single(b:RealStrip)(e:Edge):relSingle b e=mellinConstant (raised b.w e)*delta b e/delta b .ab:=by
 unfold relSingle;rw [actual_marked_mellin_coefficient,actual_gamma_raised]
 field_simp [(gammaSix_pos b).ne',(delta_pos b .ab).ne'] <;>ring
lemma actual_rel_double(b:RealStrip)(e1 e2:Edge):
 relDouble b e1 e2=mellinConstant (raised (raised b.w e1) e2)*delta b e1*(delta b e2+e1.mark e2)/delta b .ab:=by
 unfold relDouble;rw [actual_double_mellin_coefficient,actual_gamma_raised]
 field_simp [(gammaSix_pos b).ne',(delta_pos b .ab).ne'] <;>ring

def vectorReal(q:PhysicalStrip):ℝ:=1/q.p*(-2*relSingle (baseStrip q) .ac+q.p*relSingle (baseStrip q) .ae+
 2*relSingle (baseStrip q) .bc-q.p*relSingle (baseStrip q) .be)
def tensorReal(q:PhysicalStrip):ℝ:= -32*q.p^2/((q.p+1)*(q.p+2))*(relDouble (baseStrip q) .bc .be-
 relDouble (baseStrip q) .bc .ae-relDouble (baseStrip q) .ac .be+relDouble (baseStrip q) .ac .ae+relDouble (baseStrip q) .ab .ce)

lemma physical_single_slots(q:PhysicalStrip):
 mellinConstant (raised (baseStrip q).w .ac)=coeff 2 (q.p-1) 3 q.p ∧
 mellinConstant (raised (baseStrip q).w .ae)=coeff 2 (q.p-1) 2 (q.p+1) ∧
 mellinConstant (raised (baseStrip q).w .bc)=coeff 1 q.p 3 q.p ∧
 mellinConstant (raised (baseStrip q).w .be)=coeff 1 q.p 2 (q.p+1):=by
 simp only [coeff_matches]
 unfold baseStrip raised baseWeights Edge.incA Edge.incB Edge.incC Edge.incE PhysicalStrip.p
 dsimp
 exact ⟨by congr 1 <;>ring,by congr 1 <;>ring,by congr 1 <;>ring,by congr 1 <;>ring⟩
lemma physical_double_slots(q:PhysicalStrip):
 mellinConstant (raised (raised (baseStrip q).w .bc) .be)=coeff 1 (q.p+1) 3 (q.p+1) ∧
 mellinConstant (raised (raised (baseStrip q).w .bc) .ae)=coeff 2 q.p 3 (q.p+1) ∧
 mellinConstant (raised (raised (baseStrip q).w .ac) .be)=coeff 2 q.p 3 (q.p+1) ∧
 mellinConstant (raised (raised (baseStrip q).w .ac) .ae)=coeff 3 (q.p-1) 3 (q.p+1) ∧
 mellinConstant (raised (raised (baseStrip q).w .ab) .ce)=coeff 2 q.p 3 (q.p+1):=by
 simp only [coeff_matches]
 unfold baseStrip raised baseWeights Edge.incA Edge.incB Edge.incC Edge.incE PhysicalStrip.p
 dsimp
 exact ⟨by congr 1 <;>ring,by congr 1 <;>ring,by congr 1 <;>ring,by congr 1 <;>ring,by congr 1 <;>ring⟩

theorem actual_vector_read(q:PhysicalStrip):vectorReal q=vectorTransform q.p q.s q.t q.u:=by
 obtain ⟨AB,AC,AE,BC,BE,CE⟩:=actual_physical_slots q
 obtain ⟨H1,H2,H3,H4⟩:=physical_single_slots q
 have d:1<dab q.p q.s:=by unfold dab;linarith [q.hs']
 have a:0<dac q.t:=by unfold dac;linarith [q.ht]
 have b:0<dae q.p q.u:=by unfold dae;linarith [q.hu']
 have c:0<dbe q.p q.t:=by unfold dbe;linarith [q.p_ge,q.ht]
 unfold vectorReal vectorTransform
 rw [actual_rel_single,actual_rel_single,actual_rel_single,actual_rel_single,H1,H2,H3,H4,AB,AC,AE,BC,BE,
   shifted_ratio d a,shifted_ratio d b,shifted_ratio d c]
 ring

theorem actual_vector_polynomial(q:PhysicalStrip):vectorReal q=C0 q.p*(q.p*(q.t-q.u)+(q.p-2)^2)/(q.p*(q.p-q.s)):=by
 rw [actual_vector_read,reduced_vector q.p_ge q.hs' q.ht q.hu']

theorem actual_tensor_read(q:PhysicalStrip):tensorReal q=
 AdS5CFT4.Protected.Witten.Graviton.MixedTensor.MellinRead.tensorTransform q.p q.s q.t q.u:=by
 open AdS5CFT4.Protected.Witten.Graviton.MixedTensor.MellinRead in
 obtain ⟨AB,AC,AE,BC,BE,CE⟩:=actual_physical_slots q
 obtain ⟨H1,H2,H3,H4,H5⟩:=physical_double_slots q
 have d:1<dab q.p q.s:=by unfold dab;linarith [q.hs']
 have a:0<dac q.t:=by unfold dac;linarith [q.ht]
 have b:0<dae q.p q.u:=by unfold dae;linarith [q.hu']
 have c:0<dbe q.p q.t:=by unfold dbe;linarith [q.p_ge,q.ht]
 unfold tensorReal AdS5CFT4.Protected.Witten.Graviton.MixedTensor.MellinRead.tensorTransform
 rw [actual_rel_double,actual_rel_double,actual_rel_double,actual_rel_double,actual_rel_double,H1,H2,H3,H4,H5,AB,AC,AE,BC,BE,CE]
 simp [Edge.mark]
 open AdS5CFT4.Protected.Witten.Graviton.MixedTensor.MellinRead in
 rw [double_shift d b c,double_shift d b b,double_shift d a c,double_shift d a b,one_shift (by linarith:dab q.p q.s>0)]
 field_simp [show dab q.p q.s-1≠0 by linarith,show q.p+1≠0 by linarith [q.p_ge],show q.p+2≠0 by linarith [q.p_ge]] <;>ring <;>exact Or.inl True.intro

theorem actual_tensor_polynomial(q:PhysicalStrip):tensorReal q=
 -32*q.p^2/((q.p+1)*(q.p+2))*C0 q.p*(2*AdS5CFT4.Protected.Witten.Graviton.MixedTensor.MellinRead.numerator q.p q.s q.t q.u/(q.p-q.s)+dab q.p q.s/2):=by
 rw [actual_tensor_read,AdS5CFT4.Protected.Witten.Graviton.MixedTensor.MellinRead.reduced_tensor q.p_ge q.hs' q.ht q.hu']
#print axioms actual_physical_slots
#print axioms actual_vector_polynomial
#print axioms actual_tensor_polynomial
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Mixed
