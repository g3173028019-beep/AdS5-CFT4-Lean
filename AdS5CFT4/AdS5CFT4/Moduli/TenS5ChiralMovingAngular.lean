import AdS5CFT4.Moduli.TenS5ChiralZeroJetProjection
noncomputable section
namespace AdS5CFT4.Moduli.ChiralStaticAmbient
open ChiralTTGeometry Finset
open scoped BigOperators
def theta(t s u:Vec):Vec:=applyStrain s (z t u)
def thetaJ(t s:Vec)(a b:Axis):ℝ:=s b*t b*delta a b
lemma actual_thetaJet(t s u:Vec)(a b:Axis):HasDerivAt (fun x=>theta t s (line u a x) b) (thetaJ t s a b) 0:=by
 unfold theta applyStrain thetaJ
 apply ((actual_zJet t u a b).const_mul (s b)).congr_deriv;ring
lemma actual_theta_sym(t s:Vec)(a b:Axis):thetaJ t s a b=thetaJ t s b a:=by
 by_cases h:a=b
 · subst b;rfl
 · simp [thetaJ,delta,h,Ne.symm h]
def oJ(t:Vec)(F:Three)(u:Vec)(a i j:Axis):ℝ:=(t a*F a i j-2*t a*z t u a*rad t F u i j/Δ t u)/Δ t u
def flowWedge(t s:Vec)(F:Three)(u:Vec):Three:=wedge (theta t s u) (omega t F u)
def flowWJet(t s:Vec)(F:Three)(u:Vec)(a i j k:Axis):ℝ:=
 thetaJ t s a i*omega t F u j k+theta t s u i*oJ t F u a j k-
 (thetaJ t s a j*omega t F u i k+theta t s u j*oJ t F u a i k)+
 (thetaJ t s a k*omega t F u i j+theta t s u k*oJ t F u a i j)
lemma actual_flowWJet(t s:Vec)(F:Three)(u:Vec)(a i j k:Axis)(hp:Δ t u≠0):
 HasDerivAt (fun x=>flowWedge t s F (line u a x) i j k) (flowWJet t s F u a i j k) 0:=by
 have O(b c:Axis):HasDerivAt (fun x=>omega t F (line u a x) b c) (oJ t F u a b c) 0:=actual_omegaJet t F u a b c hp
 unfold flowWedge wedge
 apply ((((actual_thetaJet t s u a i).fun_mul (O j k)).fun_sub ((actual_thetaJet t s u a j).fun_mul (O i k))).fun_add ((actual_thetaJet t s u a k).fun_mul (O i j))).congr_deriv
 simp only [line0];unfold flowWJet;ring
def ext4(H:Vec→Three)(u:Vec)(i j k l:Axis):ℝ:=deriv (fun x=>H (line u i x) j k l) 0-deriv (fun x=>H (line u j x) i k l) 0+deriv (fun x=>H (line u k x) i j l) 0-deriv (fun x=>H (line u l x) i j k) 0
def wedge13(v:Vec)(H:Three)(i j k l:Axis):ℝ:=v i*H j k l-v j*H i k l+v k*H i j l-v l*H i j k
/-- Actual angular exterior derivative in anisotropic ambient u chart,
θ=(Sz)^flat, z=Tu. Diagonal T,S give closed θ rather than an
assumed vanishing omitted bidegree. -/
theorem actual_dW(t s:Vec)(F:Three)(u:Vec)(i j k l:Axis)(hp:Δ t u≠0):
 ext4 (flowWedge t s F) u i j k l= -wedge13 (theta t s u) (fun a b c=>extD (omega t F) u a b c) i j k l:=by
 have J(a b c:Axis):deriv (fun x=>omega t F (line u a x) b c) 0=oJ t F u a b c:=(actual_omegaJet t F u a b c hp).deriv
 unfold ext4
 rw [(actual_flowWJet t s F u i j k l hp).deriv,(actual_flowWJet t s F u j i k l hp).deriv,(actual_flowWJet t s F u k i j l hp).deriv,(actual_flowWJet t s F u l i j k hp).deriv]
 unfold flowWJet wedge13 extD;simp_rw [J]
 rw [actual_theta_sym t s j i,actual_theta_sym t s k i,actual_theta_sym t s l i,actual_theta_sym t s k j,actual_theta_sym t s l j,actual_theta_sym t s l k]
 ring
/-- From actual normalized Hodge velocity: a* d_x C2/i is the
pullback of χ'F+χρ3(S)F−2χθ∧ω for either complementary real
ambient triple; original F5 (4,1) electric=+2*dx∧θ. -/
def flowB(t s:Vec)(F:Three)(c b:ℝ)(u:Vec)(i j k:Axis):ℝ:=(b+c*weight s i j k)*F i j k-2*c*flowWedge t s F u i j k
lemma actual_flowBJet(t s:Vec)(F:Three)(c b:ℝ)(u:Vec)(a i j k:Axis)(hp:Δ t u≠0):
 HasDerivAt (fun x=>flowB t s F c b (line u a x) i j k) (-2*c*flowWJet t s F u a i j k) 0:=by
 unfold flowB
 apply ((hasDerivAt_const (0:ℝ) ((b+c*weight s i j k)*F i j k)).fun_sub ((actual_flowWJet t s F u a i j k hp).const_mul (2*c))).congr_deriv
 ring
/-- True (4,4) original Hodge exterior row at nonzero DT. Product
star sign + for (1,2), external fourform precedes angular d with
sign +; iF5_41∧G03 has exactly this coefficient. These product-form
orientation inputs are explicit. No other 10d field sectors claimed. -/
theorem actual_moving_fourrow(t s:Vec)(F:Three)(c b:ℝ)(u:Vec)(i j k l:Axis)(hp:Δ t u≠0):
 ext4 (flowB t s F c b) u i j k l=2*c*wedge13 (theta t s u) (fun a b c=>extD (omega t F) u a b c) i j k l:=by
 have E:ext4 (flowB t s F c b) u i j k l= -2*c*ext4 (flowWedge t s F) u i j k l:=by
   unfold ext4
   rw [(actual_flowBJet t s F c b u i j k l hp).deriv,(actual_flowBJet t s F c b u j i k l hp).deriv,(actual_flowBJet t s F c b u k i j l hp).deriv,(actual_flowBJet t s F c b u l i j k hp).deriv,(actual_flowWJet t s F u i j k l hp).deriv,(actual_flowWJet t s F u j i k l hp).deriv,(actual_flowWJet t s F u k i j l hp).deriv,(actual_flowWJet t s F u l i j k hp).deriv]
   ring
 rw [E,actual_dW t s F u i j k l hp];ring
#print axioms actual_thetaJet
#print axioms actual_flowWJet
#print axioms actual_dW
#print axioms actual_moving_fourrow
end AdS5CFT4.Moduli.ChiralStaticAmbient
