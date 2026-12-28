import AdS5CFT4.SUSY.FullMixedTraceQuotient
import AdS5CFT4.SUSY.HarmonicIntegratedGram
import AdS5CFT4.SUSY.HarmonicOccupationOrthogonal
import AdS5CFT4.SUSY.FullMixedAngularMarkBridge
/-! A physically normalized finite marked occupation basis has
an automatically Hermitian measured angular density. No
independent spinHerm assumption for this density is needed.
Closure of the selected block, and actual single-letter
normalization identification, remain explicit. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarkedAngular
open FullMixed Finset
open scoped Classical BigOperators

def normalize {K L:ℕ} (M:Mark K L):Mark K L where
  read:=M.read
  injective:=M.injective
  scale u:=((Real.sqrt (HarmonicPair.normWeight (M.read u)):ℝ):ℂ)⁻¹
  nonzero u:=inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 (HarmonicPair.normWeight_pos _)).ne')
  physical:=M.physical

def orthonormal {K L:ℕ} (M:Mark K L):Prop:=
  ∀u v:LPair K L,HarmonicPair.gram (vector M u) (vector M v)=if u=v then 1 else 0

theorem normalized_orthonormal {K L:ℕ} (M:Mark K L):orthonormal (normalize M) := by
  intro u v
  unfold vector
  rw [HarmonicPair.gram_smul_left,HarmonicPair.gram_smul_right,HarmonicPair.gram_basis_read]
  by_cases H:u=v
  · subst v
    simp only [if_pos rfl,normalize]
    let W:=HarmonicPair.normWeight (M.read u)
    have P:0<W:=HarmonicPair.normWeight_pos _
    have N:((Real.sqrt W:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 P).ne'
    change star (((Real.sqrt W:ℝ):ℂ)⁻¹)*(((Real.sqrt W:ℝ):ℂ)⁻¹*(W:ℂ))=1
    simp only [Complex.star_def,map_inv₀,Complex.conj_ofReal]
    field_simp [N]
    exact_mod_cast (Real.sq_sqrt P.le).symm
  · have J:M.read u≠M.read v:=fun J=>H (M.injective J)
    simp [H,J,normalize]

lemma read_sum_gram {K L:ℕ}(M:Mark K L)(h:orthonormal M)
    (c:LPair K L→ℂ)(v:LPair K L):
    HarmonicPair.gram (vector M v) (∑u:LPair K L,c u • vector M u)=c v := by
  change HarmonicPair.gramRight (vector M v) (∑u,c u • vector M u)=_
  rw [map_sum]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,
      show ∀u, HarmonicPair.gramRight (vector M v) (vector M u)=if v=u then 1 else 0
        from fun u=>h v u]
  simp

lemma read_sum_gram_left {K L:ℕ}(M:Mark K L)(h:orthonormal M)
    (c:LPair K L→ℂ)(v:LPair K L):
    HarmonicPair.gram (∑u:LPair K L,c u • vector M u) (vector M v)=star (c v) := by
  rw [←HarmonicPair.gram_hermitian,read_sum_gram M h]

theorem actual_mark_spinHerm {K L:ℕ}(M:Mark K L)(h:orthonormal M)
    (P:closed M HarmonicPair.integratedH) :
    spinHerm (fun u v=>matrixRead M HarmonicPair.integratedH u v) := by
  intro u v
  have E:=HarmonicPair.integrated_Adj (vector M v) (vector M u)
  rw [actual_closed_read M _ P v,actual_closed_read M _ P u,read_sum_gram_left M h,read_sum_gram M h] at E
  exact E

theorem actual_mark_H_adjoint {K L N m:ℕ}(M:Mark K L)(h:orthonormal M)
    (P:closed M HarmonicPair.integratedH) (u v:TraceQuot K L N m) :
    quotientGram (physicalH (fun i j=>matrixRead M HarmonicPair.integratedH i j) u) v=
      quotientGram u (physicalH (fun i j=>matrixRead M HarmonicPair.integratedH i j) v) :=
  physical_adjoint _ (actual_mark_spinHerm M h P) u v

#print axioms normalized_orthonormal
#print axioms actual_mark_spinHerm
#print axioms actual_mark_H_adjoint
end AdS5CFT4.SUSY.MarkedAngular
