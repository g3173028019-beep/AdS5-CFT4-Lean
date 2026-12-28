import AdS5CFT4.Gauge.KKNonAbelianPfaffianDet
import AdS5CFT4.Protected.IIBInternalScalarMass
import AdS5CFT4.Protected.IIBInternalTwoFormAmbient
/-! Round T=I, mixed gauge×tensor (5,3) residual. For one elementary
ambient term C=⟨F_B^{ab},B_c⟩ a♭∧b♭∧c♭, actual F_B Y is minus
`generator a b y` in current project convention, V_i=P_y e_i.
The LHS curvature insertion in d(*G_(2,1)) and subtracting magnetic
F5(2,3)∧G(3,0) give respectively the determinant terms below,
common L³ stripped: curv=ε(y,Pc,F_BY,u,v,w), mag=(y·c)ε(y,Pa,Pb,u,v,w).
Subtracting electric F5(3,2)∧G(2,1) adds +i C|tan. Actual original
RR formulas hep-th/0003103 Eq3,4, retained C2/first-order tensor
input as in verified TensorGaugeObstruction. This gives the full
mixed angular source, not full 42-scalar nonlinear E6 equations.
Standard oriented Hodge basis evaluation and standard tangent
pullback of exterior derivative are explicit geometric inputs. -/
noncomputable section
namespace AdS5CFT4.Moduli.TensorChiralSource
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Protected.KK.ThreeForm (scalarMass signS)
open AdS5CFT4.Protected.KK.InternalTwo (linC linC_basis dAmbient pd6)
open scoped Matrix BigOperators
def curvPiece(y a b c u v w:Vec):ℝ:=det6 ![y,projection y c,-generator a b y,u,v,w]
def magPiece(y a b c u v w:Vec):ℝ:=dot y c*det6 ![y,projection y a,projection y b,u,v,w]
lemma proj_second(y a b u v w:Vec):det6 ![y,projection y a,b,u,v,w]=det6 ![y,a,b,u,v,w]:=by
 have E:=decomp y a
 conv_rhs=>rw [E]
 rw [det_second_add,det_second_smul,det_repeat01,mul_zero,zero_add]
/-- Actual global angular Hodge geometry; the two original terms
complete the missing ambient third-vector normal projection. -/
theorem actual_geom(y a b c u v w:Vec)(hy:unit y)(hu:tangent y u)(hv:tangent y v)(hw:tangent y w):
 curvPiece y a b c u v w+magPiece y a b c u v w=det6 ![a,b,c,u,v,w]:=by
 have C:curvPiece y a b c u v w=det6 ![a,b,projection y c,u,v,w]:=by
   rw [determinant_contraction y a b (projection y c) u v w hy (projection_tangent y c hy) hu hv hw]
   unfold curvPiece omega5
   rw [←neg_one_smul ℝ (generator a b y),det_third_smul,swap12 y (generator a b y) (projection y c) u v w]
   ring
 have M:magPiece y a b c u v w=dot y c*det6 ![a,b,y,u,v,w]:=by
   unfold magPiece;rw [det_projection_third y (projection y a) b u v w,proj_second]
   have E:det6 ![y,a,b,u,v,w]=det6 ![a,b,y,u,v,w]:=by linarith [swap01 y a b u v w,swap12 a y b u v w]
   rw [E]
 rw [C,M]
 conv_rhs=>rw [decomp y c]
 rw [det_third_add,det_third_smul];ring
abbrev Slot6:=Finset I
abbrev Coeff:=Slot6→ℂ
def slots6:Finset Slot6:=univ.filter (fun S=>S.card=3)
def ix6(S:Slot6)(n:ℕ):I:=((List.finRange 6).filter (fun j=>j∈S)).getD n 0
def e(S:Slot6)(n:ℕ):Vec:=cartAxis (ix6 S n)
def beta(a b c u v w:Vec):ℝ:=dot a u*(dot b v*dot c w-dot b w*dot c v)-dot a v*(dot b u*dot c w-dot b w*dot c u)+dot a w*(dot b u*dot c v-dot b v*dot c u)
def basisBeta(S:Slot6)(u v w:Vec):ℝ:=beta (e S 0) (e S 1) (e S 2) u v w
def basisStar(S:Slot6)(u v w:Vec):ℝ:=det6 ![e S 0,e S 1,e S 2,u,v,w]
def sgn6(S J:Slot6):ℤ:=(-1)^((S.product J).filter (fun p:I×I=>p.2 < p.1)).card
def star6(A:Coeff)(S:Slot6):ℂ:=(sgn6 Sᶜ S:ℂ)*A Sᶜ
def plus(A:Coeff)(S:Slot6):ℂ:=(A S-Complex.I*star6 A S)/2
set_option maxRecDepth 5000 in
lemma sign_square : ∀S:Slot6,S.card=3→sgn6 Sᶜ S*sgn6 S Sᶜ= -1:=by decide
lemma actual_star_square(A:Coeff)(S:Slot6)(h:S.card=3):star6 (star6 A) S= -A S:=by
 unfold star6;rw [compl_compl]
 have E:(sgn6 Sᶜ S:ℂ)*(sgn6 S Sᶜ:ℂ)= -1:=by exact_mod_cast sign_square S h
 linear_combination (A S)*E
lemma actual_plus_eigen(A:Coeff)(S:Slot6)(h:S.card=3):star6 (plus A) S=Complex.I*plus A S:=by
 have E:(sgn6 Sᶜ S:ℂ)*(sgn6 S Sᶜ:ℂ)= -1:=by exact_mod_cast sign_square S h
 simp only [star6,plus,compl_compl]
 linear_combination -(Complex.I*A S/2)*E+((sgn6 Sᶜ S:ℂ)*A Sᶜ/2)*Complex.I_sq
lemma actual_source_coeff(A:Coeff)(S:Slot6):star6 A S+Complex.I*A S=2*Complex.I*plus A S:=by
 unfold plus;linear_combination (star6 A S)*Complex.I_sq
/-- Standard Hodge volume eval on actual ordered orthonormal
basis. `hodgeBasis` below is the usual cofactor interpretation of
the oriented determinant, explicitly not a newly proved identity. -/
def eval(A:Coeff)(u v w:Vec):ℂ:=∑S∈slots6,A S*(basisBeta S u v w:ℂ)
def hEval(A:Coeff)(u v w:Vec):ℂ:=∑S∈slots6,A S*(basisStar S u v w:ℂ)
def compEmb:Slot6↪Slot6:=⟨compl,compl_injective⟩
lemma actual_complements:slots6.map compEmb=slots6:=by decide
lemma hodge_eval(A:Coeff)(u v w:Vec)
 (hodgeBasis:∀S:Slot6,S.card=3→basisStar S u v w=(sgn6 S Sᶜ:ℝ)*basisBeta Sᶜ u v w):hEval A u v w=eval (star6 A) u v w:=by
 unfold hEval eval
 calc _=∑S∈slots6,A S*(sgn6 S Sᶜ:ℂ)*(basisBeta Sᶜ u v w:ℂ):=by
       apply sum_congr rfl;intro S h;rw [hodgeBasis S (mem_filter.mp h).2];push_cast;ring
      _=_:=by
       conv_lhs=>rw [←actual_complements,Finset.sum_map]
       apply sum_congr rfl;intro S _
       change A Sᶜ*(sgn6 Sᶜ Sᶜᶜ:ℂ)*(basisBeta Sᶜᶜ u v w:ℂ)=_
       simp only [compl_compl,star6];ring
/-- Linear sum of actual source terms in the full elementary
ambient 3-form basis, factoring out common physical L³. -/
def rawSource(A:Coeff)(y u v w:Vec):ℂ:=∑S∈slots6,A S*(((curvPiece y (e S 0) (e S 1) (e S 2) u v w+magPiece y (e S 0) (e S 1) (e S 2) u v w:ℝ):ℂ)+Complex.I*(basisBeta S u v w:ℂ))
theorem actual_projected_source(A:Coeff)(y u v w:Vec)(hy:unit y)(hu:tangent y u)(hv:tangent y v)(hw:tangent y w)
 (hodgeBasis:∀S:Slot6,S.card=3→basisStar S u v w=(sgn6 S Sᶜ:ℝ)*basisBeta Sᶜ u v w):
 rawSource A y u v w=2*Complex.I*eval (plus A) u v w:=by
 have E:rawSource A y u v w=hEval A u v w+Complex.I*eval A u v w:=by
   unfold rawSource hEval eval
   simp_rw [actual_geom y _ _ _ u v w hy hu hv hw,basisStar,mul_add,sum_add_distrib]
   congr 1;rw [mul_sum];apply sum_congr rfl;intro S _;ring
 rw [E,hodge_eval A u v w hodgeBasis]
 unfold eval
 simp_rw [mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro S _
 linear_combination (basisBeta S u v w:ℂ)*actual_source_coeff A S
/-- True ambient derivative of arbitrary constant cyclic 3-form
contraction, not just old selected holomorphic highest mode. -/
def radial(C:I→I→I→ℂ)(y:Vec)(i j:I):ℂ:=linC (fun l=>C l i j) y
lemma actual_d(C:I→I→I→ℂ)(hc:∀i j k,C j k i=C i j k)(y:Vec)(i j k:I):
 dAmbient (radial C) y i j k=3*C i j k:=by
 unfold dAmbient pd6 radial;simp only [ContinuousLinearMap.fderiv,linC_basis]
 have H:=hc i j k
 rw [H,(hc j k i).trans H];ring
/-- Product Hodge signs in outward oriented normal+tangent frame. -/
abbrev Slot5:=Finset (Fin 5)
def emb5:Fin 5↪I:=⟨Fin.succ,Fin.succ_injective _⟩
def normal(J:Slot5):Slot6:=insert 0 (J.map emb5)
set_option maxRecDepth 6000 in
lemma frame_sign : ∀J:Slot5,J.card=2→(normal J).card=3 ∧ (normal J)ᶜ=(Jᶜ).map emb5 ∧ sgn6 (normal J)ᶜ (normal J)= -(signS Jᶜ):=by decide
/-- On the sourced +i ambient eigenspace the true internal signed
curl is −3i (unit sphere); angular dη=3β from actual_d. -/
theorem actual_frame_curl(A:Coeff)(J:Slot5)(h:J.card=2):
 (signS Jᶜ:ℂ)*(3*plus A ((Jᶜ).map emb5))= -3*Complex.I*plus A (normal J):=by
 obtain ⟨h1,h2,h3⟩:=frame_sign J h
 have E:=actual_plus_eigen A (normal J) h1
 unfold star6 at E;rw [h3,h2] at E;push_cast at E
 linear_combination -3*E
/-- Use independent actual IIB scalar reduction scalarMass=μ²+4μ/L;
physical S5 radius divides unit curl by L. Standard Δ≥2 branch. -/
lemma actual_light_mass {L:ℝ}(lp:0<L):L^2*scalarMass (-3/L) L= -3:=by unfold scalarMass;field_simp [lp.ne'] <;>ring
lemma actual_light_dimension {L:ℝ}(lp:0<L)(d:ℝ)(hd:2≤d)(ind:d*(d-4)=L^2*scalarMass (-3/L) L):d=3:=by
 rw [actual_light_mass lp] at ind
 have E:(d-1)*(d-3)=0:=by linear_combination ind
 rcases mul_eq_zero.mp E with E|E<;>linarith
#print axioms actual_geom
#print axioms actual_plus_eigen
#print axioms actual_projected_source
#print axioms actual_d
#print axioms actual_frame_curl
#print axioms actual_light_dimension
end AdS5CFT4.Moduli.TensorChiralSource
