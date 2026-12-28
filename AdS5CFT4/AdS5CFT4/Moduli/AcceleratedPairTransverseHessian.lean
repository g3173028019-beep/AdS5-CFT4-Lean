import AdS5CFT4.Moduli.AcceleratedPairInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Actual orthogonal AdS5 transverse displacement of the connected
accelerating worldsheet. Orthogonal coordinate is εY(τ,σ); its real
rank-one Gram term follows from genuine extra coordinate tangent rows.
No mixing with the active embedding coordinates is assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.AcceleratedPair
open Real Matrix Filter Set
open scoped Topology
abbrev V4:=Fin 4→ℝ
def extendTangent(v:V)(p:ℝ):V4:=![v 0,v 1,v 2,p]
def mDot4(u v:V4):ℝ:= -(u 0*v 0)+u 1*v 1+u 2*v 2+u 3*v 3
lemma extended_dot(u v:V)(p q:ℝ):mDot4 (extendTangent u p) (extendTangent v q)=mDot u v+p*q:=by rfl
def transverseEmbedding(b e τ σ:ℝ)(Y:ℝ→ℝ→ℝ):V4:=
 extendTangent (embed b τ σ) (e*Y τ σ)
theorem transverse_tau_jet(b e τ σ:ℝ)(hτ:τ∈patch)(Y:ℝ→ℝ→ℝ)(u:ℝ)
 (J:HasDerivAt (fun t=>Y t σ) u τ)(i:Fin 4):
 HasDerivAt (fun t=>transverseEmbedding b e t σ Y i)
  (extendTangent (tauTangent b τ σ) (e*u) i) τ:=by
 fin_cases i
 · exact tau_jet b τ σ hτ 0
 · exact tau_jet b τ σ hτ 1
 · exact tau_jet b τ σ hτ 2
 · exact J.const_mul e
theorem transverse_sigma_jet(b e τ σ:ℝ)(Y:ℝ→ℝ→ℝ)(v:ℝ)
 (J:HasDerivAt (Y τ) v σ)(i:Fin 4):
 HasDerivAt (fun s=>transverseEmbedding b e τ s Y i)
  (extendTangent (sigmaTangent b τ σ) (e*v) i) σ:=by
 fin_cases i
 · exact sigma_jet b τ σ 0
 · exact sigma_jet b τ σ 1
 · exact sigma_jet b τ σ 2
 · exact J.const_mul e
def transverseGram(L b τ σ e u v:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
 let A:=extendTangent (tauTangent b τ σ) (e*u)
 let B:=extendTangent (sigmaTangent b τ σ) (e*v)
 (L^2/(embed b τ σ 2)^2) • !![mDot4 A A,mDot4 A B;mDot4 B A,mDot4 B B]
def cScale(L σ:ℝ):ℝ:=L^2/(cos σ)^2
def kScale(L b τ σ:ℝ):ℝ:=L^2/(embed b τ σ 2)^2
theorem actual_transverse_gram{L b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)(e u v:ℝ):
 transverseGram L b τ σ e u v=
 !![-cScale L σ+kScale L b τ σ*e^2*u^2,kScale L b τ σ*e^2*u*v;
    kScale L b τ σ*e^2*u*v,cScale L σ+kScale L b τ σ*e^2*v^2]:=by
 have T:cos τ≠0:=(cos_patch hτ).ne'
 have S:cos σ≠0:=(cos_patch hσ).ne'
 unfold transverseGram
 dsimp only
 simp only [extended_dot,tangent_tt _ _ _ hτ,tangent_ss _ _ _ hτ,tangent_ts _ _ _ hτ]
 rw [mDot_symm (sigmaTangent b τ σ),tangent_ts _ _ _ hτ]
 apply Matrix.ext
 intro i j
 fin_cases i <;>fin_cases j <;>simp [kScale,cScale,embed,Matrix.smul_apply,smul_eq_mul] <;>
 field_simp [hb.ne',T,S] <;>ring
theorem actual_det_quadratic{L b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)(e u v:ℝ):
 -(transverseGram L b τ σ e u v).det=
 (cScale L σ)^2+cScale L σ*kScale L b τ σ*e^2*(v^2-u^2):=by
 rw [actual_transverse_gram hb hτ hσ,Matrix.det_fin_two_of]
 ring
def reducedArea(c k D e:ℝ):ℝ:=c*sqrt (1+(k*D/c)*e^2)
theorem actual_transverse_area{L b τ σ:ℝ}(hL:0<L)(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)(e u v:ℝ):
 sqrt (-(transverseGram L b τ σ e u v).det)=
 reducedArea (cScale L σ) (kScale L b τ σ) (v^2-u^2) e:=by
 have C:0<cScale L σ:=div_pos (sq_pos_of_pos hL) (sq_pos_of_pos (cos_patch hσ))
 rw [actual_det_quadratic hb hτ hσ]
 unfold reducedArea
 have E:(cScale L σ)^2+cScale L σ*kScale L b τ σ*e^2*(v^2-u^2)=
  (cScale L σ)^2*(1+(kScale L b τ σ*(v^2-u^2)/cScale L σ)*e^2):=by field_simp [C.ne']
 rw [E,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq C.le]
def areaFirst(c k D e:ℝ):ℝ:=k*D*e/sqrt (1+(k*D/c)*e^2)
theorem reduced_area_jet{c:ℝ}(hc:0<c)(k D e:ℝ)(P:0<1+(k*D/c)*e^2):
 HasDerivAt (reducedArea c k D) (areaFirst c k D e) e:=by
 have A:=(((hasDerivAt_pow 2 e).const_mul (k*D/c)).const_add 1).sqrt P.ne'
 apply (A.const_mul c).congr_deriv
 unfold areaFirst
 simp
 field_simp [hc.ne',(sqrt_pos.mpr P).ne']
 <;>ring
lemma reduced_area_near(c k D:ℝ):∀ᶠ e in 𝓝 (0:ℝ),0<1+(k*D/c)*e^2:=by
 have C:ContinuousAt (fun e:ℝ=>1+(k*D/c)*e^2) 0:=by fun_prop
 have H:Tendsto (fun e:ℝ=>1+(k*D/c)*e^2) (𝓝 0) (𝓝 1):=by simpa using C.tendsto
 exact H (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))
theorem actual_reduced_second{c:ℝ}(hc:0<c)(k D:ℝ):
 HasDerivAt (deriv (reducedArea c k D)) (k*D) 0:=by
 have A:HasDerivAt (fun e:ℝ=>k*D*e) (k*D) 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_mul (k*D)
 have B:=(((hasDerivAt_pow 2 (0:ℝ)).const_mul (k*D/c)).const_add 1).sqrt (by norm_num)
 have H:HasDerivAt (areaFirst c k D) (k*D) 0:=by
  apply (A.div B (by norm_num)).congr_deriv
  norm_num
 apply H.congr_of_eventuallyEq
 filter_upwards [reduced_area_near c k D] with e he
 exact (reduced_area_jet hc k D e he).deriv
theorem actual_transverse_Hessian{L b τ σ:ℝ}(hL:0<L)(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)(u v:ℝ):
 HasDerivAt (deriv (fun e=>sqrt (-(transverseGram L b τ σ e u v).det)))
   (kScale L b τ σ*(v^2-u^2)) 0:=by
 have C:0<cScale L σ:=div_pos (sq_pos_of_pos hL) (sq_pos_of_pos (cos_patch hσ))
 have E:(fun e=>sqrt (-(transverseGram L b τ σ e u v).det))=
  reducedArea (cScale L σ) (kScale L b τ σ) (v^2-u^2):=
  funext fun e=>actual_transverse_area hL hb hτ hσ e u v
 rw [E]
 exact actual_reduced_second C _ _
#print axioms transverse_tau_jet
#print axioms actual_det_quadratic
#print axioms actual_transverse_Hessian
end AdS5CFT4.Moduli.AcceleratedPair
