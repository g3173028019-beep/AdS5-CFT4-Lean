import AdS5CFT4.Localization.SurfaceWishartMeasured
import AdS5CFT4.Localization.SurfaceCPOGaussian
/-! Literal coordinate restriction of all selected rectangular
trace moments in the original finite complex Gaussian product.
Injectivity identifies the actual holomorphic-antiholomorphic
matching count, including all repeated entries. We do not require
the general measure-map wrapper for unrelated observables. -/
noncomputable section
open MeasureTheory Finset
open scoped Classical ComplexConjugate
namespace AdS5CFT4.Localization.SurfaceWishart
open AdS5CFT4.Protected Gaussian FlavorWick

def embedded(m n:ℕ):Fin m×Fin n↪SurfaceCPO.Edge (Fin (m+n)) where
  toFun e:=(Fin.castAdd n e.1,Fin.natAdd m e.2)
  inj' := by
    intro a b H
    apply Prod.ext
    · have Q:=congrArg Prod.fst H
      apply Fin.ext
      exact congrArg (fun i:Fin (m+n)↦i.val) Q
    · have Q:=congrArg Prod.snd H
      apply Fin.ext
      have V:=congrArg (fun i:Fin (m+n)↦i.val) Q
      simp at V
      omega
def restriction{m n:ℕ}(z:SurfaceCPO.State (Fin (m+n))):State m n:=fun ij↦z (embedded m n ij)

lemma sew_injective{ι κ:Type*}[Fintype ι][Fintype κ]{k:ℕ}(e:ι↪κ)(f g:Fin k→ι):
    sew (e∘f) (e∘g)=sew f g:=by
  unfold sew
  apply sum_congr rfl;intro p _
  have E:(e∘f)∘p=e∘g↔f∘p=g:=by
    constructor
    · intro H;funext i;exact e.injective (congrFun H i)
    · intro H;exact congrArg (fun h:Fin k→ι↦e∘h) H
  simp [E]
lemma originalWord_L1{m n k:ℕ}(u:Fin k→Fin m)(v:Fin k→Fin n):
    Integrable (fun z:SurfaceCPO.State (Fin (m+n))↦integrand u v (restriction z)) (ensemble (SurfaceCPO.Edge (Fin (m+n)))):=
  actual_L1 ((embedded m n)∘leftWord u v) ((embedded m n)∘rightWord u v)
lemma originalWord_moment{m n k:ℕ}(u:Fin k→Fin m)(v:Fin k→Fin n):
    (∫z:SurfaceCPO.State (Fin (m+n)),integrand u v (restriction z) ∂ensemble (SurfaceCPO.Edge (Fin (m+n))))=
      (sew (leftWord u v) (rightWord u v):ℂ):=by
  have H:=actual_sewing ((embedded m n)∘leftWord u v) ((embedded m n)∘rightWord u v)
  rw [sew_injective] at H
  exact H
theorem originalTrace_moment{m n k:ℕ}(K:0<k):
    (∫z:SurfaceCPO.State (Fin (m+n)),Matrix.trace ((A (restriction z))^k) ∂ensemble (SurfaceCPO.Edge (Fin (m+n))))=moment m n k:=by
  simp_rw [trace_expand K]
  rw [integral_finsetSum _ (fun u _↦integrable_finsetSum _ (fun v _↦originalWord_L1 u v))]
  simp_rw [integral_finsetSum _ (fun v _↦originalWord_L1 _ v),originalWord_moment]
  exact (raw_moment K).symm
#print axioms sew_injective
#print axioms originalTrace_moment
end AdS5CFT4.Localization.SurfaceWishart
