import AdS5CFT4.Protected.UnequalMixedPhysicalStrip

/-! The actual local massive Proca and Fierz–Pauli exchange densities
previously paired with the original mixed currents/stress. Identify
ALL their original marked terms with the now rigorously transformed
unequal-weight D-functions and physical cross-ratio profiles. No
postulated Mellin-exchange formula or guessed angular factor. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Mixed
open Real MeasureTheory Set Filter Mellin
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.VectorExchange.Mixed (base mark exchange base_L1 complete_contact)
open AdS5CFT4.Protected.Witten.Graviton.MixedTensor (doubleMark tensorDiagram integrated_tensor factor pval)

lemma actual_base_density(n:ℕ)(a b c e:E4)(P:Point 4):density (baseWeights n) a b c e P=base n a b c e P:=by
 unfold density baseWeights base Kraw
 simp only [rpow_one,rpow_two]
 have H:(n:ℝ)+1=((n+1:ℕ):ℝ):=by push_cast;rfl
 have J:(n:ℝ)+2=((n+2:ℕ):ℝ):=by push_cast;rfl
 rw [H,J,rpow_natCast,rpow_natCast]
lemma actual_base_L1(n:ℕ){a b c e:E4}(h:separated a b c e):Integrable (density (baseWeights n) a b c e) (halfSpace 4):=
 (base_L1 n h).congr (Eventually.of_forall fun P=>(actual_base_density n a b c e P).symm)
lemma actual_mark_density(n:ℕ)(i:Edge)(a b c e:E4)(P:Point 4):
 markedDensity (baseWeights n) i a b c e P=mark n a b c e (pointPair i a b c e).1 (pointPair i a b c e).2 P:=by
 unfold markedDensity markFactor mark;rw [actual_base_density]
lemma actual_double_density(n:ℕ)(i j:Edge)(a b c e:E4)(P:Point 4):
 doubleDensity (baseWeights n) i j a b c e P=doubleMark n a b c e (pointPair i a b c e).1 (pointPair i a b c e).2 (pointPair j a b c e).1 (pointPair j a b c e).2 P:=by
 unfold doubleDensity markFactor doubleMark;rw [actual_base_density]

def singleProfile(n:ℕ)(i:Edge)(U V:ℝ):ℝ:=amplitudeScale (raised (baseWeights n) i)*markedProfile (baseWeights n) i U V
def twoProfile(n:ℕ)(i j:Edge)(U V:ℝ):ℝ:=amplitudeScale (raised (raised (baseWeights n) i) j)*doubleProfile (baseWeights n) i j U V
lemma original_single_mark(n:ℕ)(i:Edge){a b c e:E4}(h:separated a b c e):
 let s:=orderedSix h
 (∫P,mark n a b c e (pointPair i a b c e).1 (pointPair i a b c e).2 P ∂halfSpace 4)=externalScale (baseWeights n) s*singleProfile n i s.crossU s.crossV:=by
 dsimp only
 simp_rw [←actual_mark_density]
 rw [actual_marked_integral _ i h (actual_base_L1 n h)]
 unfold singleProfile;ring
lemma original_double_mark(n:ℕ)(i j:Edge){a b c e:E4}(h:separated a b c e):
 let s:=orderedSix h
 (∫P,doubleMark n a b c e (pointPair i a b c e).1 (pointPair i a b c e).2 (pointPair j a b c e).1 (pointPair j a b c e).2 P ∂halfSpace 4)=externalScale (baseWeights n) s*twoProfile n i j s.crossU s.crossV:=by
 dsimp only
 simp_rw [←actual_double_density]
 rw [actual_double_marked_integral _ i j h (actual_base_L1 n h)]
 unfold twoProfile;ring
lemma external_lowered(w:Weights)(s:Six):externalScale w s/s.ab=externalScale (raised w .ab) s:=by
 have H:=actual_edge_distance_calibration s .ab
 simp [edgeDist,bias,Edge.mark] at H
 rw [externalScale_raised]
 apply (div_eq_iff s.h1.ne').mpr
 linear_combination -externalScale w s*H

def vectorProfile(n:ℕ)(U V:ℝ):ℝ:=1/((n:ℝ)+2)*(-2*singleProfile n .ac U V+((n:ℝ)+2)*singleProfile n .ae U V+
 2*singleProfile n .bc U V-((n:ℝ)+2)*singleProfile n .be U V)
def tensorProfile(n:ℕ)(U V:ℝ):ℝ:= -32*((n:ℝ)+2)^2/(((n:ℝ)+3)*((n:ℝ)+4))*(twoProfile n .bc .be U V-twoProfile n .bc .ae U V-
 twoProfile n .ac .be U V+twoProfile n .ac .ae U V+twoProfile n .ab .ce U V)

theorem original_vector_position(n:ℕ){a b c e:E4}(h:separated a b c e):
 let s:=orderedSix h
 exchange n a b c e=externalScale (raised (baseWeights n) .ab) s*vectorProfile n s.crossU s.crossV:=by
 dsimp only
 let s:=orderedSix h
 have A:=original_single_mark n .ac h;have B:=original_single_mark n .ae h;have C:=original_single_mark n .bc h;have D:=original_single_mark n .be h
 simp only [pointPair] at A B C D
 rw [(complete_contact n h).2,A,B,C,D]
 have E:dist a b^2=s.ab:=rfl
 rw [E,←external_lowered]
 unfold vectorProfile;dsimp [s];simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem original_tensor_position(n:ℕ){a b c e:E4}(h:separated a b c e):
 let s:=orderedSix h
 tensorDiagram n a b c e=externalScale (raised (baseWeights n) .ab) s*tensorProfile n s.crossU s.crossV:=by
 dsimp only
 let s:=orderedSix h
 have A:=original_double_mark n .bc .be h;have B:=original_double_mark n .bc .ae h;have C:=original_double_mark n .ac .be h
 have D:=original_double_mark n .ac .ae h;have E:=original_double_mark n .ab .ce h
 simp only [pointPair] at A B C D E
 rw [(integrated_tensor n h).2,A,B,C,D,E]
 have Q:dist a b^2=s.ab:=rfl
 unfold factor pval
 rw [Q,←external_lowered]
 unfold tensorProfile;dsimp [s];simp only [div_eq_mul_inv,mul_inv_rev];ring
#print axioms original_vector_position
#print axioms original_tensor_position
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Mixed
