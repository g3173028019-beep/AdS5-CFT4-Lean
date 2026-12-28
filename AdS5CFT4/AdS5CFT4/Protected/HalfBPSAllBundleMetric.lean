import AdS5CFT4.Protected.HalfBPSAllStateTTStar
noncomputable section
namespace AdS5CFT4.Protected.HalfBPSAllBundle
open MvPolynomial Complex Finset Filter Set
open AdS5CFT4.Protected.HalfBPSAllTTStar (g22 physical_g22)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate Topology
variable {V:Type*}[Fintype V][DecidableEq V]
abbrev P(V:Type*):=MvPolynomial V ℂ
def fieldScale(c:ℂ):P V→ₐ[ℂ]P V:=aeval (fun i=>C c*X i)
lemma eval_fieldScale(c:ℂ)(F:P V)(z:V→ℂ):eval z (fieldScale c F)=eval (c • z) F:=by
 induction F using MvPolynomial.induction_on with
 | C b=>simp [fieldScale]
 | add F G HF HG=>simp only [map_add,HF,HG]
 | mul_X F i H=>rw [map_mul,map_mul,H,map_mul];simp [fieldScale,Pi.smul_apply,smul_eq_mul]
lemma actual_homogeneous_scale(c:ℂ)(F:P V){J:ℕ}(H:F.IsHomogeneous J):fieldScale c F=C (c^J)*F:=by
 apply MvPolynomial.funext;intro z
 rw [eval_fieldScale,H.eval_smul,map_mul,eval_C]

def fieldFrame(y:ℝ)(F:P V):P V:=fieldScale (((Real.sqrt y)⁻¹:ℝ):ℂ) F
def weight(J:ℕ)(y:ℝ):ℝ:=y^(-(J:ℝ))
lemma weight_pos(J:ℕ){y:ℝ}(hy:0<y):0<weight J y:=Real.rpow_pos_of_pos hy _

theorem actual_frame_Gram(y:ℝ)(hy:0<y)(F G:P V){J:ℕ}(HF:F.IsHomogeneous J)(HG:G.IsHomogeneous J):
 Gaussian.inner (fieldFrame y F) (fieldFrame y G)=(weight J y:ℂ)*Gaussian.inner F G:=by
 unfold fieldFrame
 rw [actual_homogeneous_scale _ F HF,actual_homogeneous_scale _ G HG,inner_scalarL,inner_scalarR,map_pow,Complex.conj_ofReal,←mul_assoc]
 have A:(Real.sqrt y)⁻¹*(Real.sqrt y)⁻¹=y⁻¹:=by rw [←pow_two,inv_pow,Real.sq_sqrt hy.le]
 have E:(((Real.sqrt y)⁻¹:ℝ):ℂ)^J*(((Real.sqrt y)⁻¹:ℝ):ℂ)^J=(weight J y:ℂ):=by
  rw [←mul_pow,←Complex.ofReal_mul,A,←Complex.ofReal_pow,weight,Real.rpow_neg hy.le,Real.rpow_natCast,inv_pow]
 rw [E]
lemma weight_jet(J:ℕ){y:ℝ}(hy:0<y):HasDerivAt (weight J) (-(J:ℝ)/y*weight J y) y:=by
 have H:=Real.hasDerivAt_rpow_const (p:=-(J:ℝ)) (Or.inl hy.ne')
 convert H using 1
 · rfl
 · rw [Real.rpow_sub_one hy.ne'];unfold weight;ring
section Matrices
variable {I:Type*}[Fintype I][DecidableEq I]
def baseGram(F:I→P V):Matrix I I ℂ:=fun i j=>Gaussian.inner (F i) (F j)
def actualGram(F:I→P V)(y:ℝ):Matrix I I ℂ:=fun i j=>Gaussian.inner (fieldFrame y (F i)) (fieldFrame y (F j))
theorem actual_Gram_matrix(F:I→P V){J:ℕ}(H:∀i,(F i).IsHomogeneous J)(y:ℝ)(hy:0<y):actualGram F y=(weight J y:ℂ) • baseGram F:=by
 ext i j;exact actual_frame_Gram y hy (F i) (F j) (H i) (H j)
lemma actual_entry_deriv(F:I→P V){J:ℕ}(H:∀i,(F i).IsHomogeneous J)(y:ℝ)(hy:0<y)(i j:I):
 deriv (fun t:ℝ=>actualGram F t i j) y= ((-(J:ℝ)/y*weight J y:ℝ):ℂ)*baseGram F i j:=by
 have E:(fun t:ℝ=>actualGram F t i j)=ᶠ[𝓝 y](fun t:ℝ=>(weight J t:ℂ)*baseGram F i j):=by
  filter_upwards [Ioi_mem_nhds hy] with t ht;exact actual_frame_Gram t ht (F i) (F j) (H i) (H j)
 rw [E.deriv_eq,((weight_jet J hy).ofReal_comp.mul_const (baseGram F i j)).deriv]

theorem actual_invGram_connection(F:I→P V){J:ℕ}(H:∀i,(F i).IsHomogeneous J)(B:Matrix I I ℂ)(HB:B*baseGram F=1)(y:ℝ)(hy:0<y):
 ((weight J y:ℂ)⁻¹ • B)*(show Matrix I I ℂ from fun i j=>deriv (fun t:ℝ=>actualGram F t i j) y)=(-(J:ℂ)/(y:ℂ)) • (1:Matrix I I ℂ):=by
 have E:(fun i j=>deriv (fun t:ℝ=>actualGram F t i j) y :Matrix I I ℂ)=((-(J:ℝ)/y*weight J y:ℝ):ℂ) • baseGram F:=by ext i j;exact actual_entry_deriv F H y hy i j
 rw [E,Matrix.smul_mul,Matrix.mul_smul,smul_smul,HB]
 have R:(weight J y:ℂ)⁻¹*((-(J:ℝ)/y*weight J y:ℝ):ℂ)= -(J:ℂ)/(y:ℂ):=by
  push_cast;field_simp [show (weight J y:ℂ)≠0 by exact_mod_cast (weight_pos J hy).ne',show (y:ℂ)≠0 by exact_mod_cast hy.ne'] <;>ring
 rw [R]
end Matrices
/-- Actual Imτ jet; mixed ∂τ∂τbar is one quarter of the y∂² operator. -/
def conn(J:ℕ)(y:ℝ):ℝ:= -(J:ℝ)/y
lemma conn_jet(J:ℕ){y:ℝ}(hy:0<y):HasDerivAt (conn J) ((J:ℝ)/y^2) y:=by
 convert (hasDerivAt_const y (-(J:ℝ))).div (hasDerivAt_id y) hy.ne' using 1
 · rfl
 · simp only [id_eq,zero_mul,zero_sub,neg_mul,one_mul] <;> ring

def frameCurvature(J:ℕ)(y:ℝ):ℝ:= -(deriv (conn J) y)/4
lemma actual_frame_curvature(J:ℕ){y:ℝ}(hy:0<y):frameCurvature J y= -(J:ℝ)/(4*y^2):=by
 rw [frameCurvature,(conn_jet J hy).deriv];ring
/-- Baggio--Niarchos--Papadodimas Eq(3.8): chiral physical frame
curvature equals frame term plus R/(4c)g22, c=d/4,R=2J. -/
theorem physical_chiral_curvature_zero(J:ℕ)(hd:0<Fintype.card V){y:ℝ}(hy:0<y):
 frameCurvature J y+(2*(J:ℝ)/(4*((Fintype.card V:ℝ)/4)))*(g22 (V:=V) (1/(4*y))).re=0:=by
 have E:g22 (V:=V) (1/(4*y))=((((Fintype.card V:ℝ)/(8*y^2)):ℝ):ℂ):=by rw [physical_g22 y hy];push_cast;rfl
 rw [actual_frame_curvature J hy,E,Complex.ofReal_re]
 field_simp [show (Fintype.card V:ℝ)≠0 by exact_mod_cast hd.ne',hy.ne'] <;>ring
#print axioms actual_frame_Gram
#print axioms actual_Gram_matrix
#print axioms actual_entry_deriv
#print axioms actual_invGram_connection
#print axioms physical_chiral_curvature_zero
end AdS5CFT4.Protected.HalfBPSAllBundle
