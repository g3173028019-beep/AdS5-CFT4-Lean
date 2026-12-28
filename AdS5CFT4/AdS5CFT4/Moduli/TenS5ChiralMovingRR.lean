import AdS5CFT4.Moduli.TenS5ChiralMovingExternal
noncomputable section
namespace AdS5CFT4.Moduli.ChiralMoving
open Finset Real ChiralTTGeometry ChiralStaticAmbient
open ChiralZeroJetAcceleration (clock)
open scoped BigOperators
def c2Den(d z0 s p:Vec)(x:ℝ)(i j:Axis):ℝ:=flowNorm z0 s p x*flowD d s p x i*flowD d s p x j
def c2Path(d z0 s p:Vec)(F:Three)(c b m x:ℝ)(i j:Axis):ℝ:=chiPath c b m x*flowRad z0 s p F x i j/c2Den d z0 s p x i j
lemma actual_c2DenJet(d z0 s p:Vec)(i j:Axis)(hp:normZ z0≠0):HasDerivAt (fun x=>c2Den d z0 s p x i j) ((2*qZ z0 s+s i+s j)*normZ z0*d i*d j) 0:=by
 unfold c2Den
 apply (((actual_normJet z0 s p hp).fun_mul (actual_Djet d s p 0 i)).fun_mul (actual_Djet d s p 0 j)).congr_deriv
 simp [actual_norm0,actual_D0,flowVel] <;>ring
/-- Actual fixed-y lower C2 coordinate component (BHS lower-block
read previously verified), e^i=dy^i/d_i. ω was the genuine anisotropic
ambient form ι_zF/Δ in this e-frame. -/
lemma actual_C2_read(d s p y:Vec)(dn:∀i,d i≠0)(F:Three)(c b m x:ℝ)(i j:Axis)(hp:flowNorm (fun a=>d a*y a) s p x≠0):
 c2Path d (fun a=>d a*y a) s p F c b m x i j=chiPath c b m x*omega (flowT d s p x) F (flowU d s p y x) i j/(flowD d s p x i*flowD d s p x j):=by
 have Z:z (flowT d s p x) (flowU d s p y x)=flowD (fun a=>d a*y a) s p x:=funext (actual_flowZ d s p y dn x)
 have P:Δ (flowT d s p x) (flowU d s p y x)=flowNorm (fun a=>d a*y a) s p x:=by unfold Δ moment flowNorm normZ;rw [Z];simp
 have Q:rad (flowT d s p x) F (flowU d s p y x) i j=flowRad (fun a=>d a*y a) s p F x i j:=by unfold rad flowRad nRad;rw [Z]
 have ni:flowD d s p x i≠0:=mul_ne_zero (dn i) (exp_ne_zero _)
 have nj:flowD d s p x j≠0:=mul_ne_zero (dn j) (exp_ne_zero _)
 unfold c2Path c2Den omega;rw [P,Q];field_simp [hp,ni,nj] <;>ring
def GxRaw(z0 s:Vec)(F:Three)(c b:ℝ)(i j:Axis):ℝ:=(b*nRad z0 F i j+c*Eraw z0 s F i j)/normZ z0
/-- Literal original C2 derivative and moving e-frame normalization.
No scalar first-derivative source term omitted: b=χ', Eraw the strain. -/
theorem actual_rawC2_derivative(d z0 s p:Vec)(dn:∀i,d i≠0)(F:Three)(c b m:ℝ)(i j:Axis)(hp:normZ z0≠0):
 d i*d j*deriv (fun x=>c2Path d z0 s p F c b m x i j) 0=GxRaw z0 s F c b i j:=by
 have hn:c2Den d z0 s p 0 i j≠0:=by simp [c2Den,actual_norm0,actual_D0,hp,dn]
 have H:=((actual_chiJet c b m).fun_mul (actual_radJet z0 s p F i j)).fun_div (actual_c2DenJet d z0 s p i j hp) hn
 unfold c2Path;rw [H.deriv]
 simp [chiPath,clock,c2Den,actual_norm0,actual_D0,actual_rad0]
 unfold GxRaw Eraw;field_simp [hp,dn i,dn j] <;>ring
/-- Original F41 electric component T⁻¹DT ×Y_i DY^i, diagonal
T_i=d_i²,T'_i=2d_i²s_i; DY fixed-y chart and coframe conversion
DY_i=d_i e^i. Original orientation of ScalarBianchiEuler is +. -/
def raw41(d s y:Vec)(i:Axis):ℝ:=((d i)^2)⁻¹*(2*(d i)^2*s i)*y i*d i
lemma actual_raw41(d s y:Vec)(dn:∀i,d i≠0)(i:Axis):raw41 d s y i=2*applyStrain s (fun a=>d a*y a) i:=by unfold raw41 applyStrain;field_simp [dn i] <;>ring
/-- Actual F41∧G12 component, after i factor removed in chiral row.
Product-form input: spacelike *dx∧dx=vol5, crossing one internal
slot gives minus, with F41=+*dx∧raw41. -/
def source41(d s p y:Vec)(F:Three)(c b m:ℝ)(i j k:Axis):ℝ:= -wedge (raw41 d s y) (fun a b0=>d a*d b0*deriv (fun x=>c2Path d (fun l=>d l*y l) s p F c b m x a b0) 0) i j k
theorem actual_source41(d s p y:Vec)(dn:∀i,d i≠0)(F:Three)(c b m:ℝ)(i j k:Axis)(hp:normZ (fun a=>d a*y a)≠0):
 source41 d s p y F c b m i j k= -2*(b*wedgeAt (fun a=>d a*y a) s F i j k+c*EPair (fun a=>d a*y a) s F i j k):=by
 unfold source41 wedge;rw [actual_raw41 d s y dn i,actual_raw41 d s y dn j,actual_raw41 d s y dn k];simp_rw [actual_rawC2_derivative d (fun a=>d a*y a) s p dn F c b m _ _ hp]
 unfold GxRaw wedgeAt EPair wedge;ring
/-- Actual external derivative minus actual RR mixed source. Remaining
static magnetic/electric pieces use StaticResidual; no gauge, τ const,
linear chiral at arbitrary diagonal T/radial first and second jets. -/
theorem actual_original_external(d s p y:Vec)(dn:∀i,d i≠0)(F:Three)(c b m h:ℝ)(i j k:Axis)(hp:normZ (fun a=>d a*y a)≠0)(J:ℝ→ℝ)(Jn:J 0≠0)(hJ:HasDerivAt J (h*J 0) 0):
 (den30 d i j k/J 0)*deriv (fun x=>J x*Bpath (fun a=>d a*y a) s p F c b m x i j k/den3 d s p x i j k) 0-source41 d s p y F c b m i j k=
 (m+h*b+c*(weight (p+h•s) i j k-(weight s i j k)^2))*F i j k-2*c*wedgeAt (fun a=>d a*y a) (p+h•s) F i j k:=by
 rw [actual_source41 d s p y dn F c b m i j k hp]
 linear_combination actual_external_cancel d (fun a=>d a*y a) s p dn F c b m h i j k hp J Jn hJ
#print axioms actual_C2_read
#print axioms actual_rawC2_derivative
#print axioms actual_raw41
#print axioms actual_source41
#print axioms actual_original_external
end AdS5CFT4.Moduli.ChiralMoving
