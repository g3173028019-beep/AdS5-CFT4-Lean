import AdS5CFT4.Moduli.CoulombCubicPotential
noncomputable section
namespace AdS5CFT4.Moduli.TrianglePolarized
open Matrix Finset CoulombInteraction
open scoped BigOperators Matrix
abbrev V:=Fin 6→ℝ
def xpos(d e:V):Positions 3:=fun a I=>if a=0 then d I+e I else if a=1 then e I else 0
def field(u v w:V):Scalars 3:=fun I=>!![0,(u I:ℂ),(w I:ℂ);(u I:ℂ),0,(v I:ℂ);(w I:ℂ),(v I:ℂ),0]
def wed(a b:V)(I J:Fin 6):ℝ:=a I*b J-b I*a J
lemma field_H(u v w:V):HermitianScalars (field u v w):=by
 intro I;unfold Matrix.IsHermitian
 ext a b;fin_cases a <;>fin_cases b <;>norm_num [field,Matrix.conjTranspose_apply]
lemma field_trace(u v w:V)(I:Fin 6):(field u v w I).trace=0:=by
 norm_num [field,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
/-- Actual original arbitrary polarized three-color trace contraction. -/
lemma actual_color_term(d e u v w:V)(I J:Fin 6):
 matrixCross (linearBracket (xpos d e) (field u v w) I J) (bracket (field u v w I) (field u v w J))=
 2*(wed d u I J*wed w v I J+wed e v I J*wed u w I J+wed (d+e) w I J*wed u v I J):=by
 unfold matrixCross
 simp_rw [linearBracket_entry,original_bracket_entries]
 norm_num [xpos,field,displacement,wed,pairRe,Fin.sum_univ_succ,Pi.add_apply,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] <;>ring
lemma sep(a b c d:V):
 (∑I:Fin 6,∑J:Fin 6,(a I*c I)*(b J*d J))=(a⬝ᵥc)*(b⬝ᵥd):=by
 unfold dotProduct
 simp_rw [←mul_sum]
 rw [←sum_mul]
lemma actual_wedge_pair(a b c d:V):
 (∑I:Fin 6,∑J:Fin 6,wed a b I J*wed c d I J)=2*((a⬝ᵥc)*(b⬝ᵥd)-(a⬝ᵥd)*(b⬝ᵥc)):=by
 have E(I J:Fin 6):wed a b I J*wed c d I J=(a I*c I)*(b J*d J)-(a I*d I)*(b J*c J)-(b I*c I)*(a J*d J)+(b I*d I)*(a J*c J):=by unfold wed;ring
 simp_rw [E,sum_add_distrib,sum_sub_distrib,sep]
 ring
theorem actual_raw_cubic(d e u v w:V):
 rawCubic (xpos d e) (field u v w)=4*((d⬝ᵥw)*(u⬝ᵥv)-(d⬝ᵥv)*(u⬝ᵥw)+(e⬝ᵥu)*(v⬝ᵥw)-(e⬝ᵥw)*(v⬝ᵥu)+((d+e)⬝ᵥu)*(w⬝ᵥv)-((d+e)⬝ᵥv)*(w⬝ᵥu)):=by
 unfold rawCubic
 calc _=2*((∑I:Fin 6,∑J:Fin 6,wed d u I J*wed w v I J)+(∑I:Fin 6,∑J:Fin 6,wed e v I J*wed u w I J)+(∑I:Fin 6,∑J:Fin 6,wed (d+e) w I J*wed u v I J)):=by
        simp_rw [actual_color_term,mul_add,sum_add_distrib,←mul_sum]
      _=_:=by rw [actual_wedge_pair,actual_wedge_pair,actual_wedge_pair];ring
/-- Actual original transverse W root scalar cubic, not a scattering amplitude. -/
theorem actual_transverse_cubic(d e u v w:V)(hu:d⬝ᵥu=0)(hv:e⬝ᵥv=0)(hw:(d+e)⬝ᵥw=0):
 rawCubic (xpos d e) (field u v w)=8*((d⬝ᵥw)*(u⬝ᵥv)-(d⬝ᵥv)*(u⬝ᵥw)+(e⬝ᵥu)*(v⬝ᵥw)):=by
 have H:e⬝ᵥw= -(d⬝ᵥw):=by rw [add_dotProduct] at hw;linarith
 rw [actual_raw_cubic,add_dotProduct,add_dotProduct,hu,hv,H,dotProduct_comm v u,dotProduct_comm w v,dotProduct_comm w u]
 ring
theorem collinear_zero(d e u v w:V)(a:ℝ)(an:a≠0)(ap:a+1≠0)(col:d=a•e)
 (hu:d⬝ᵥu=0)(hv:e⬝ᵥv=0)(hw:(d+e)⬝ᵥw=0):rawCubic (xpos d e) (field u v w)=0:=by
 have U:e⬝ᵥu=0:=by
   have hu' := hu
   rw [col,smul_dotProduct,smul_eq_mul] at hu'
   exact (mul_eq_zero.mp hu').resolve_left an
 have W:e⬝ᵥw=0:=by
   have hw' := hw
   rw [col,add_dotProduct,smul_dotProduct,smul_eq_mul] at hw'
   exact (mul_eq_zero.mp (show (a+1)*(e⬝ᵥw)=0 by linarith)).resolve_left ap
 rw [actual_transverse_cubic d e u v w hu hv hw,col,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,U,W,hv]
 ring
def gram(d e:V):ℝ:=(d⬝ᵥd)*(e⬝ᵥe)-(d⬝ᵥe)^2
def orthV(d e:V):V:=d-((d⬝ᵥe)/(e⬝ᵥe))•e
lemma actual_orth_v(d e:V)(en:e⬝ᵥe≠0):e⬝ᵥorthV d e=0:=by
 unfold orthV
 rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_comm e d]
 field_simp [en] <;>ring
lemma actual_projected_area(d e:V)(en:e⬝ᵥe≠0):d⬝ᵥorthV d e=gram d e/(e⬝ᵥe):=by
 unfold orthV gram
 rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
 field_simp [en] <;>ring
/-- Common unit normal n exists by ordinary six-dimensional linear
algebra; actual selected unnormalized orthV polarization. -/
theorem actual_noncollinear_strength(d e n:V)(en:e⬝ᵥe≠0)(nd:d⬝ᵥn=0)(ne:e⬝ᵥn=0)(nn:n⬝ᵥn=1):
 rawCubic (xpos d e) (field n (orthV d e) n)= -8*(gram d e/(e⬝ᵥe)):=by
 have H:(d+e)⬝ᵥn=0:=by rw [add_dotProduct,nd,ne,add_zero]
 rw [actual_transverse_cubic d e n (orthV d e) n nd (actual_orth_v d e en) H,nd,ne,nn,actual_projected_area d e en]
 ring
theorem actual_geometric_nonzero(d e n:V)(ep:0<e⬝ᵥe)(gp:0<gram d e)(nd:d⬝ᵥn=0)(ne:e⬝ᵥn=0)(nn:n⬝ᵥn=1):
 rawCubic (xpos d e) (field n (orthV d e) n)<0:=by
 rw [actual_noncollinear_strength d e n ep.ne' nd ne nn]
 nlinarith [div_pos gp ep]
theorem actual_selected_potential_odd {g:ℝ}(gn:g≠0)(d e n:V)(en:e⬝ᵥe≠0)(nd:d⬝ᵥn=0)(ne:e⬝ᵥn=0)(nn:n⬝ᵥn=1)(t:ℝ):
 scalarPotential g (shiftedScalars (xpos d e) (field n (orthV d e) n) t)-scalarPotential g (shiftedScalars (xpos d e) (field n (orthV d e) n) (-t))=
 -8*t^3*gram d e/(g^2*(e⬝ᵥe)):=by
 rw [actual_potential_polynomial _ _ (field_H _ _ _) _,actual_potential_polynomial _ _ (field_H _ _ _) _]
 unfold cubicCoefficient
 rw [actual_noncollinear_strength d e n en nd ne nn]
 field_simp [gn,en] <;>ring
#print axioms actual_color_term
#print axioms actual_wedge_pair
#print axioms actual_raw_cubic
#print axioms actual_transverse_cubic
#print axioms collinear_zero
#print axioms actual_noncollinear_strength
#print axioms actual_geometric_nonzero
#print axioms actual_selected_potential_odd
end AdS5CFT4.Moduli.TrianglePolarized
