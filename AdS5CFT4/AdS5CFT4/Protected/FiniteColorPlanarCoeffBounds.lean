import AdS5CFT4.Protected.FiniteColorPlanarMarkedCount
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators
variable {m:ℕ}
def scalarRouteSelect(adj:Bool)(p:PN (m+2))(rev:Bool)(e:ScalarMark m):Prop:=
 let t:=scalarMarkPair rev e
 if adj then t.1=p t.2 else t.1≠p t.2
def scalarSelectedCount(adj rev flip:Bool)(q p:PN (m+2)):ℕ:=∑e:ScalarMark m,if scalarRouteSelect adj p rev e ∧ scalarMarkStep rev flip p e=q then 1 else 0
lemma scalar_selected_le_marked(adj rev flip:Bool)(q p:PN (m+2)):scalarSelectedCount adj rev flip q p≤scalarMarkedCount rev flip q p:=by
 unfold scalarSelectedCount scalarMarkedCount
 apply sum_le_sum;intro e _
 by_cases E:scalarMarkStep rev flip p e=q
 · by_cases H:scalarRouteSelect adj p rev e <;> simp [E,H]
 · simp [E]
def scalarMarkedCoeff(adj:Bool)(q p:PN (m+2)):ℂ:=
 ((scalarSelectedCount adj false false q p:ℂ)-(scalarSelectedCount adj false true q p:ℂ))+
 ((scalarSelectedCount adj true false q p:ℂ)-(scalarSelectedCount adj true true q p:ℂ))
lemma scalar_selected_diff_bound(adj rev:Bool)(q p:PN (m+2)):
 ‖(scalarSelectedCount adj rev false q p:ℂ)-(scalarSelectedCount adj rev true q p:ℂ)‖≤(scalarMarkedCount rev false q p:ℝ)+(scalarMarkedCount rev true q p:ℝ):=by
 calc _≤‖(scalarSelectedCount adj rev false q p:ℂ)‖+‖(scalarSelectedCount adj rev true q p:ℂ)‖:=norm_sub_le _ _
      _≤_:=by
        simp only [Complex.norm_natCast]
        exact add_le_add (by exact_mod_cast scalar_selected_le_marked adj rev false q p) (by exact_mod_cast scalar_selected_le_marked adj rev true q p)
lemma scalar_coeff_abs_bound(adj:Bool)(q p:PN (m+2)):
 ‖scalarMarkedCoeff adj q p‖≤((scalarMarkedCount false false q p:ℝ)+(scalarMarkedCount false true q p:ℝ))+((scalarMarkedCount true false q p:ℝ)+(scalarMarkedCount true true q p:ℝ)):=by
 unfold scalarMarkedCoeff
 exact (norm_add_le _ _).trans (add_le_add (scalar_selected_diff_bound adj false q p) (scalar_selected_diff_bound adj true q p))
private lemma four_route_sum_bound {I:Type*}[Fintype I](g:Bool→Bool→I→ℕ)(B:ℕ)(H:∀r b,∑i:I,g r b i≤B):
 (∑i:I,(((g false false i:ℝ)+(g false true i:ℝ))+((g true false i:ℝ)+(g true true i:ℝ))))≤4*(B:ℝ):=by
 simp only [sum_add_distrib]
 have H'(r b:Bool):(∑i:I,(g r b i:ℝ))≤(B:ℝ):=by exact_mod_cast H r b
 linarith only [H' false false,H' false true,H' true false,H' true true]
theorem actual_scalar_coeff_row(adj:Bool)(q:PN (m+2)):(∑p:PN (m+2),‖scalarMarkedCoeff adj q p‖)≤4*((m+2:ℕ):ℝ)^2:=by
 calc _≤∑p:PN (m+2),(((scalarMarkedCount false false q p:ℝ)+(scalarMarkedCount false true q p:ℝ))+((scalarMarkedCount true false q p:ℝ)+(scalarMarkedCount true true q p:ℝ))):=sum_le_sum (fun p _=>scalar_coeff_abs_bound adj q p)
      _≤4*(((m+2)*(m+2):ℕ):ℝ):=four_route_sum_bound (fun r b p=>scalarMarkedCount r b q p) ((m+2)*(m+2)) (fun r b=>actual_marked_count_row q r b)
      _=_:=by push_cast;ring
theorem actual_scalar_coeff_col(adj:Bool)(p:PN (m+2)):(∑q:PN (m+2),‖scalarMarkedCoeff adj q p‖)≤4*((m+2:ℕ):ℝ)^2:=by
 calc _≤∑q:PN (m+2),(((scalarMarkedCount false false q p:ℝ)+(scalarMarkedCount false true q p:ℝ))+((scalarMarkedCount true false q p:ℝ)+(scalarMarkedCount true true q p:ℝ))):=sum_le_sum (fun q _=>scalar_coeff_abs_bound adj q p)
      _≤4*(((m+2)*(m+2):ℕ):ℝ):=four_route_sum_bound (fun r b q=>scalarMarkedCount r b q p) ((m+2)*(m+2)) (fun r b=>actual_marked_count_col p r b)
      _=_:=by push_cast;ring
#print axioms actual_scalar_coeff_row
#print axioms actual_scalar_coeff_col
end AdS5CFT4.SUSY.FullMixed
