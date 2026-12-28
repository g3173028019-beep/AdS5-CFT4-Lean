import AdS5CFT4.Protected.CompactBFSL2Period

/-! Actual real coordinate-field doublet and SL(2,Z) covariance of
its local Einstein-frame kinetic + antisymmetric BF density for
arbitrary constant τ. The common positive angular/kinetic factor A
and level are held fixed in Einstein frame; no assertion that the
string-frame metric or its normalization stay fixed across duality.
Compact source period lattice transforms by actual integral matrices. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.CompactBF
open Finset Matrix UpperHalfPlane
open scoped BigOperators MatrixGroups UpperHalfPlane

def mixField(t s:ℝ)(c b:RealField):RealField:=fun x I=>t*c x I+s*b x I
def transformC(M:SL(2,ℤ))(c b:RealField):RealField:=mixField (M 0 0) (M 0 1) c b
def transformB(M:SL(2,ℤ))(c b:RealField):RealField:=mixField (M 1 0) (M 1 1) c b
lemma actual_mixed_curl(t s:ℝ)(c b:RealField)(x:Chart)
 (hc:∀I,DifferentiableAt ℝ (fun y=>c y I) x)(hb:∀I,DifferentiableAt ℝ (fun y=>b y I) x):
 dR (mixField t s c b) x=mixField t s (dR c) (dR b) x:=by
 funext I;unfold dR mixField
 rw [mul_sum,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i hi
 rw [fderiv_fun_add ((hc _).const_mul _) ((hb _).const_mul _),fderiv_const_mul (hc _),fderiv_const_mul (hb _)]
 simp;ring

def kinDensity(a:ℝ)(τ:ℍ)(b c:RealCoeff):ℝ:=∑I:Slot,if I.card=3 then hScale a 3*timeSign I*kinFactor (c I) (b I) τ else 0
def antiBF(b c db dc:RealCoeff):ℝ:=realWedge c db-realWedge b dc
def modularDensity(L A k:ℝ)(τ:ℍ)(b c:RealField)(x:Chart):ℝ:=
 -(A/2)*kinDensity (aScale L x) τ (dR b x) (dR c x)+k/2*antiBF (b x) (c x) (dR b x) (dR c x)

theorem actual_kinetic_covariance(L:ℝ)(M:SL(2,ℤ))(τ:ℍ)(b c:RealField)(x:Chart)
 (hb:∀I,DifferentiableAt ℝ (fun y=>b y I) x)(hc:∀I,DifferentiableAt ℝ (fun y=>c y I) x):
 kinDensity (aScale L x) (M • τ) (dR (transformB M c b) x) (dR (transformC M c b) x)=
 kinDensity (aScale L x) τ (dR b x) (dR c x):=by
 unfold transformB transformC
 rw [actual_mixed_curl _ _ c b x hc hb,actual_mixed_curl _ _ c b x hc hb]
 unfold kinDensity mixField
 simp_rw [kinetic_factor_covariant M τ]

/-- All metric-independent wedge signs are from the actual original
2∧3 pairing. The antisymmetric BF density is invariant exactly, not
only modulo a discarded surface term. -/
theorem actual_antiBF_covariance(M:SL(2,ℤ))(b c:RealField)(x:Chart)
 (hb:∀I,DifferentiableAt ℝ (fun y=>b y I) x)(hc:∀I,DifferentiableAt ℝ (fun y=>c y I) x):
 antiBF (transformB M c b x) (transformC M c b x) (dR (transformB M c b) x) (dR (transformC M c b) x)=
 antiBF (b x) (c x) (dR b x) (dR c x):=by
 unfold transformB transformC
 rw [actual_mixed_curl _ _ c b x hc hb,actual_mixed_curl _ _ c b x hc hb]
 unfold antiBF realWedge mixField
 rw [←sum_sub_distrib,←sum_sub_distrib]
 apply sum_congr rfl;intro I hi
 by_cases H:I.card=2
 · simp only [H,ite_true]
   linear_combination (sort5 I Iᶜ:ℝ)*(c x I*dR b x Iᶜ-b x I*dR c x Iᶜ)*determinant_real M
 · simp [H]

theorem actual_SL2_action(L A k:ℝ)(M:SL(2,ℤ))(τ:ℍ)(b c:RealField)(x:Chart)
 (hb:∀I,DifferentiableAt ℝ (fun y=>b y I) x)(hc:∀I,DifferentiableAt ℝ (fun y=>c y I) x):
 modularDensity L A k (M • τ) (transformB M c b) (transformC M c b) x=modularDensity L A k τ b c x:=by
 unfold modularDensity
 rw [actual_kinetic_covariance L M τ b c x hb hc,actual_antiBF_covariance M b c x hb hc]

/-- Zero-axion reduction checks against the preceding genuine compact
coefficient; y=1/gs and A=a_B gs are the frame-adjusted common
normalization. -/
lemma original_zero_kinetic(a:ℝ)(τ:ℍ)(hχ:τ.re=0)(b c:RealCoeff):
 kinDensity a τ b c=τ.im*realPair a 3 b b+(1/τ.im)*realPair a 3 c c:=by
 unfold kinDensity realPair
 rw [mul_sum,mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro I hi
 by_cases H:I.card=3
 · simp [H,actual_real_kinetic_factor,hχ];ring
 · simp [H]

theorem zero_axion_normalization{gs:ℝ}(hg:0<gs)(τ:ℍ)(hχ:τ.re=0)(hy:τ.im=1/gs)(L G10 α:ℝ)(b c:RealField)(x:Chart):
 modularDensity L (aB L G10 α*gs) (level L G10 α gs) τ b c x=
 -(aB L G10 α/2)*realPair (aScale L x) 3 (dR b x) (dR b x)-
 (aC L G10 α gs/2)*realPair (aScale L x) 3 (dR c x) (dR c x)+
 level L G10 α gs/2*(realWedge (c x) (dR b x)-realWedge (b x) (dR c x)):=by
 unfold modularDensity antiBF aC
 rw [original_zero_kinetic _ τ hχ,hy];field_simp [hg.ne'];ring
#print axioms actual_SL2_action
#print axioms zero_axion_normalization
end AdS5CFT4.Protected.KK.ThreeForm.CompactBF
