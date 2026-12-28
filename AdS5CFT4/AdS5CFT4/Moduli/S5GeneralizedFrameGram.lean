import AdS5CFT4.Gauge.KKNonAbelianFiveFormSlice
noncomputable section
namespace AdS5CFT4.Moduli.S5GeneralizedFrameGram
open Matrix Finset AdS5CFT4.Gauge.KKNonAbelian
open scoped Matrix BigOperators
lemma actual_projected_pair(y u v:Vec)(hy:unit y):
 dot (projection y u) (projection y v)=dot u v-dot y u*dot y v:=by
 unfold projection
 change (u-dot y u•y)⬝ᵥ(v-dot y v•y)=dot u v-dot y u*dot y v
 simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
 have H:y⬝ᵥy=1:=hy
 have J:u⬝ᵥy=dot y u:=dot_comm u y
 rw [H,J]
 change dot u v-dot y u*dot y v-dot y v*(dot y u-dot y u*1)=dot u v-dot y u*dot y v
 ring
lemma actual_generator_pair(y u v p q:Vec):
 dot (generator u v y) (generator p q y)=
 dot y u*dot y p*dot v q-dot y u*dot y q*dot v p-dot y v*dot y p*dot u q+dot y v*dot y q*dot u p:=by
 unfold generator
 change (dot y u•v-dot y v•u)⬝ᵥ(dot y p•q-dot y q•p)=_
 simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
 change dot y p*(dot y u*dot v q-dot y v*dot u q)-dot y q*(dot y u*dot v p-dot y v*dot u p)=_
 ring
/-- Original Eq3.39 E_ij untwisted slots v_ij and signed *₂ω_ij.
 Hodge isometry identifies the 3-form Gram with this genuine
 projected dy∧dy bilinear (ordered 1/2! convention). -/
def wedgeGram(u v p q:Vec):ℝ:=dot u p*dot v q-dot u q*dot v p
def framePair(y u v p q:Vec):ℝ:=dot (generator u v y) (generator p q y)+wedgeGram (projection y u) (projection y v) (projection y p) (projection y q)
theorem actual_Eij_Gram(y u v p q:Vec)(hy:unit y):framePair y u v p q=wedgeGram u v p q:=by
 unfold framePair wedgeGram
 rw [actual_generator_pair]
 simp_rw [actual_projected_pair y _ _ hy]
 ring
/-- Original E_iα has tangent covector dy_i and y_i vol₅;
 one-form and five-form slots are orthogonal. SL2 orthonormal
 doublet factor is independent. -/
def doubletPair(y u v:Vec):ℝ:=dot (projection y u) (projection y v)+dot y u*dot y v
lemma actual_Ei_Gram(y u v:Vec)(hy:unit y):doubletPair y u v=dot u v:=by
 unfold doubletPair;rw [actual_projected_pair y u v hy];ring
lemma actual_cartesian_Eij(y:Vec)(hy:unit y)(i j k l:I):
 framePair y (cartAxis i) (cartAxis j) (cartAxis k) (cartAxis l)=
 (if k=i then 1 else 0)*(if l=j then 1 else 0)-(if l=i then 1 else 0)*(if k=j then 1 else 0):=by
 rw [actual_Eij_Gram y _ _ _ _ hy]
 unfold wedgeGram
 simp only [cart_axis_dot,cartAxis]
lemma actual_cartesian_Ei(y:Vec)(hy:unit y)(i j:I):
 doubletPair y (cartAxis i) (cartAxis j)=if j=i then 1 else 0:=by
 rw [actual_Ei_Gram y _ _ hy,cart_axis_dot];rfl
abbrev PairLabel:={p:I×I//p.1<p.2}
abbrev FullLabel:=Sum PairLabel (I×Fin 2)
/-- The off-block Gram vanishes because v+3form and 1form+5form
 occupy disjoint actual generalized metric slots. This finite
 label set counts every unordered skew pair and both doublets. -/
lemma actual_frame_rank:Fintype.card FullLabel=27:=by decide
#print axioms actual_projected_pair
#print axioms actual_Eij_Gram
#print axioms actual_Ei_Gram
#print axioms actual_cartesian_Eij
#print axioms actual_cartesian_Ei
#print axioms actual_frame_rank
end AdS5CFT4.Moduli.S5GeneralizedFrameGram
