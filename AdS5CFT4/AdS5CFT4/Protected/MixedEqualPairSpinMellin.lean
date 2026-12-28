import AdS5CFT4.Protected.MixedEqualPairSpinProfile
import AdS5CFT4.Protected.MixedBFEqualPairMellin

/-! Physical real Mellin spin-one/two poles in the independent
(22)(pp) channel. Both local solutions were derived independently
from the true Maxwell/Einstein equations; no reduced 22pp tree
amplitude used. The actual trace single mark cancels the p-dependent
part of the regular tensor term, leaving −(δ_AB+1). -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22
open Real MeasureTheory Set Filter Mellin Finset
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.Graviton.MixedTensor (pval)
open AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead

lemma coeff_simple{p:ℝ}(hp:2≤p):
 coeff 2 1 (p+1) p=C0 p/p ∧ coeff 2 2 p p=C0 p ∧
 coeff 1 3 (p+1) (p+1)=C0 p/(2*p) ∧ coeff 2 2 (p+1) (p+1)=C0 p/p:=by
 unfold coeff C0
 rw [show (2+1+(p+1)+p-4)/2=p by ring,show (2+2+p+p-4)/2=p by ring,
  show (1+3+(p+1)+(p+1)-4)/2=p+1 by ring,show (2+2+(p+1)+(p+1)-4)/2=p+1 by ring]
 simp only [Gamma_one,gamma2,gamma3,Gamma_add_one (show p≠0 by linarith)]
 have H:=Gamma_pos_of_pos (show 0<p by linarith)
 exact ⟨by field_simp [H.ne',show p≠0 by linarith] <;>ring,by field_simp [H.ne'],
  by field_simp [H.ne',show p≠0 by linarith] <;>ring,by field_simp [H.ne',show p≠0 by linarith] <;>ring⟩

lemma perm_coeff(a b c e:ℝ):coeff a b c e=coeff b a e c:=by
 unfold coeff
 rw [show (a+b+c+e-4)/2=(b+a+e+c-4)/2 by ring,show 2*Gamma a*Gamma b*Gamma c*Gamma e=2*Gamma b*Gamma a*Gamma e*Gamma c by ring]
lemma perm_last(a b c e:ℝ):coeff a b c e=coeff a b e c:=by
 unfold coeff
 rw [show (a+b+c+e-4)/2=(a+b+e+c-4)/2 by ring,show 2*Gamma a*Gamma b*Gamma c*Gamma e=2*Gamma a*Gamma b*Gamma e*Gamma c by ring]

lemma single_coeffs(q:Strip):
 mellinConstant (raised (base q).w .ac)=C0 q.p/q.p ∧
 mellinConstant (raised (base q).w .ae)=C0 q.p/q.p ∧
 mellinConstant (raised (base q).w .bc)=C0 q.p/q.p ∧
 mellinConstant (raised (base q).w .be)=C0 q.p/q.p ∧
 mellinConstant (raised (base q).w .ab)=C0 q.p:=by
 have ⟨A,B,C,D⟩:=coeff_simple q.hp
 have E:=perm_last 2 1 (q.p+1) q.p
 have F:=perm_coeff 2 1 (q.p+1) q.p
 have G:=perm_coeff 2 1 q.p (q.p+1)
 simp only [Mixed.coeff_matches]
 unfold base raised lowered Edge.incA Edge.incB Edge.incC Edge.incE
 norm_num
 exact ⟨A,E.symm.trans A,G.symm.trans (E.symm.trans A),F.symm.trans A,B⟩

lemma double_coeffs(q:Strip):
 mellinConstant (raised (raised (base q).w .bc) .be)=C0 q.p/(2*q.p) ∧
 mellinConstant (raised (raised (base q).w .bc) .ae)=C0 q.p/q.p ∧
 mellinConstant (raised (raised (base q).w .ac) .be)=C0 q.p/q.p ∧
 mellinConstant (raised (raised (base q).w .ac) .ae)=C0 q.p/(2*q.p) ∧
 mellinConstant (raised (raised (base q).w .ab) .ce)=C0 q.p/q.p:=by
 have ⟨A,B,C,D⟩:=coeff_simple q.hp
 have E:=perm_coeff 1 3 (q.p+1) (q.p+1)
 simp only [Mixed.coeff_matches]
 unfold base raised lowered Edge.incA Edge.incB Edge.incC Edge.incE
 norm_num
 simp [C,D,←E]

def x(q:Strip):ℝ:=(q.p+2-q.T)/2
def y(q:Strip):ℝ:=(q.p+2-q.U)/2
def d(q:Strip):ℝ:=(2-q.S)/2
def eSlot(q:Strip):ℝ:=(2*q.p-q.S)/2
lemma dpos(q:Strip):0<d q:=by unfold d;linarith [q.hs]
lemma e_d(q:Strip):eSlot q=d q+q.p-1:=by unfold d eSlot;ring

def vectorAmplitude(q:Strip):ℝ:= -C0 q.p*(x q-y q)/d q
def tensorAmplitude(q:Strip):ℝ:=8*q.p*C0 q.p/3*((x q^2-x q*y q+y q^2)/d q-(d q+1))

theorem actual_vector_amplitude(n:ℕ)(q:Strip)(hp:q.p=pval n):
 (vectorTerms n).relative (base q)=vectorAmplitude q:=by
 obtain ⟨AB,AC,AE,BC,BE,CE⟩:=physical_slots q
 obtain ⟨A,B,C,D,E⟩:=single_coeffs q
 unfold Combination.relative vectorTerms
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Term.relative]
 rw [Mixed.actual_rel_single,Mixed.actual_rel_single,Mixed.actual_rel_single,Mixed.actual_rel_single,A,B,C,D,AB,AC,AE,BC,BE]
 unfold vectorAmplitude x y d
 rw [←hp]
 field_simp [show q.p≠0 by linarith [q.hp],show 2-q.S≠0 by linarith [q.hs]] <;>ring

theorem actual_tensor_amplitude(n:ℕ)(q:Strip)(hp:q.p=pval n):
 (tensorTerms n).relative (base q)=tensorAmplitude q:=by
 obtain ⟨AB,AC,AE,BC,BE,CE⟩:=physical_slots q
 obtain ⟨A,B,C,D,E⟩:=double_coeffs q
 have S:=(single_coeffs q).2.2.2.2
 unfold Combination.relative tensorTerms
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Term.relative]
 rw [Mixed.actual_rel_double,Mixed.actual_rel_double,Mixed.actual_rel_double,Mixed.actual_rel_double,Mixed.actual_rel_double,Mixed.actual_rel_single,A,B,C,D,E,S,AB,AC,AE,BC,BE,CE]
 simp [Edge.mark]
 unfold tensorAmplitude x y d
 rw [←hp]
 have H:(n:ℝ)=q.p-2:=by unfold pval at hp;linarith
 rw [H]
 field_simp [show q.p≠0 by linarith [q.hp],show 2-q.S≠0 by linarith [q.hs]] <;>ring

theorem actual_vector_transform(n:ℕ)(q:Strip)(hp:q.p=pval n):
 Integrable (Mixed.weighted (base q) ((vectorTerms n).shapes (base q).w)) pairs ∧
 (∫uv,Mixed.weighted (base q) ((vectorTerms n).shapes (base q).w) uv ∂pairs)=gammaSix (rise (base q) .ab)*vectorAmplitude q:=by
 have H:=(vectorTerms n).transform_sum (base q)
 exact ⟨H.1,by rw [H.2,actual_vector_amplitude n q hp]⟩
theorem actual_tensor_transform(n:ℕ)(q:Strip)(hp:q.p=pval n):
 Integrable (Mixed.weighted (base q) ((tensorTerms n).shapes (base q).w)) pairs ∧
 (∫uv,Mixed.weighted (base q) ((tensorTerms n).shapes (base q).w) uv ∂pairs)=gammaSix (rise (base q) .ab)*tensorAmplitude q:=by
 have H:=(tensorTerms n).transform_sum (base q)
 exact ⟨H.1,by rw [H.2,actual_tensor_amplitude n q hp]⟩
#print axioms actual_vector_transform
#print axioms actual_tensor_transform
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22
