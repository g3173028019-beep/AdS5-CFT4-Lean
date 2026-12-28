import AdS5CFT4.Protected.GiantTwoFormAmbientHopf
/-! The actual directional derivative of the ambient rotation
covector and its antisymmetric exterior readout. A source taking
the selected linear combination of two SO(6)-rotated KK vector
harmonics induces exactly the previously solved gauge-complete
Hopf source. The overall external bulk amplitude is not identified
with a canonically normalized CFT operator in this local leaf. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantTwoForm
open GiantFluct GiantBI AdS4CFT3.OneLoop.Frame
open AdS5CFT4.Protected.KK.InternalTwo
open AdS5CFT4.Protected.KK.ThreeForm.MixedOne (Kambient)
open Finset Complex Quaternion
open scoped Quaternion Classical

lemma actual_linear_pair(x v w:Chart6)(t:ℝ):
 ambientPair (fun i=>x i+t*v i) w=ambientPair x w+(t:ℂ)*ambientPair v w:=by
 unfold ambientPair bulkHopf Kambient secondK
 norm_num [Fin.sum_univ_succ]
 push_cast
 ring

theorem actual_directionalK(x v w:Chart6)(t:ℝ):
 HasDerivAt (fun r=>ambientPair (fun i=>x i+r*v i) w) (ambientPair v w) t:=by
 simp_rw [actual_linear_pair]
 simpa using (((hasDerivAt_id t).ofReal_comp.mul_const (ambientPair v w)).const_add (ambientPair x w))

theorem actual_exteriorK(x v w:Chart6):
 deriv (fun r=>ambientPair (fun i=>x i+r*v i) w) 0-
 deriv (fun r=>ambientPair (fun i=>x i+r*w i) v) 0=ambientCurl v w:=by
 rw [(actual_directionalK x v w 0).deriv,(actual_directionalK x w v 0).deriv,ambientCurl]

theorem mixed_source_pullback(q:H)(hq:‖q‖=1)(b β:ℝ)(i j:Fin 3):
 (b:ℂ)*ambientPair (embed q) (embed (frame i q))=hopf b i q ∧
 (β:ℂ)*ambientCurl (embed (frame i q)) (embed (frame j q))=
 hodgeBody (hopf (-2*β)) i j q:=by
 rw [actual_Hopf_pullback q i hq,actual_Hopf_curl_pullback q i j hq]
 constructor
 · fin_cases i <;>simp [hopf,GiantBI.axis]
 · fin_cases i <;>fin_cases j <;>simp [hodgeBody,hopf,GiantBI.axis] <;>ring

theorem actual_oscillator_force{y:ℝ}(hy:0<y)(w b1 f β c γ1:ℝ)
 (h:y*(w+b1)+4*y*(f+β)+2*(c-γ1)=0)(β2:ℝ):
 (w+β2)+4*(f+β)=(β2-b1)+2/y*(γ1-c):=
 (source_drive_equivalent hy f w b1 β c γ1 β2).mp h

#print axioms actual_exteriorK
#print axioms mixed_source_pullback
#print axioms actual_oscillator_force
end AdS5CFT4.Protected.GiantTwoForm
