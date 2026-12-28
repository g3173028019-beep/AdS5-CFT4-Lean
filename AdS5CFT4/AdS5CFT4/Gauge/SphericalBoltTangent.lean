import AdS5CFT4.Gauge.SphericalBoltChart
/-! Genuine parameter derivative of the smooth Euclidean bolt
metric. All Cartesian metric coefficients and their exact H
derivative remain smooth at x=y=0; no 1/ρ singularity is
hidden in the perturbation. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalBolt
open Real Filter Set
def bn(L h s:ℝ):ℝ:=L^2*h^2*(D L h+s)
def bnd(L h s:ℝ):ℝ:=L^2*(2*h*(D L h+s)+4*h^3)
def bd(L h s:ℝ):ℝ:=(D L h)^2*(h^2+s)
def bdd(L h s:ℝ):ℝ:= 8*h*D L h*(h^2+s)+(D L h)^2*2*h
def cn(L h s:ℝ):ℝ:=L^2*(D L h*L^2-h^2*s)
def cnd(L h s:ℝ):ℝ:=L^2*(4*h*L^2-2*h*s)
def cd(L h s:ℝ):ℝ:=(D L h+s)*bd L h s
def cdd(L h s:ℝ):ℝ:=4*h*bd L h s+(D L h+s)*bdd L h s
def bJet(L h s:ℝ):ℝ:=(bnd L h s*bd L h s-bn L h s*bdd L h s)/(bd L h s)^2
def cJet(L h s:ℝ):ℝ:=(cnd L h s*cd L h s-cn L h s*cdd L h s)/(cd L h s)^2
theorem D_jet(L h:ℝ):HasDerivAt (D L) (4*h) h:=by
  unfold D
  convert (((hasDerivAt_id' h).pow 2).const_mul 2).const_add (L^2) using 1 <;>ring
theorem bn_jet(L h s:ℝ):HasDerivAt (fun t=>bn L t s) (bnd L h s) h:=by
  unfold bn bnd
  have P:=((hasDerivAt_id' h).pow 2).const_mul (L^2)
  apply (P.mul ((D_jet L h).add_const s)).congr_deriv
  simp;ring
theorem bd_jet(L h s:ℝ):HasDerivAt (fun t=>bd L t s) (bdd L h s) h:=by
  unfold bd bdd
  apply (((D_jet L h).pow 2).mul (((hasDerivAt_id' h).pow 2).add_const s)).congr_deriv
  simp;ring
theorem cn_jet(L h s:ℝ):HasDerivAt (fun t=>cn L t s) (cnd L h s) h:=by
  unfold cn cnd
  apply ((((D_jet L h).mul_const (L^2)).sub (((hasDerivAt_id' h).pow 2).mul_const s)).const_mul (L^2)).congr_deriv
  simp <;>ring
theorem cd_jet(L h s:ℝ):HasDerivAt (fun t=>cd L t s) (cdd L h s) h:=
  ((D_jet L h).add_const s).fun_mul (bd_jet L h s)
theorem bd_pos {L h s:ℝ}(lp:0<L)(hp:0<h)(sp:0≤s):0<bd L h s:=by unfold bd D;positivity
theorem cd_pos {L h s:ℝ}(lp:0<L)(hp:0<h)(sp:0≤s):0<cd L h s:=by unfold cd;exact mul_pos (by unfold D;positivity) (bd_pos lp hp sp)
theorem actual_b_jet {L h s:ℝ}(lp:0<L)(hp:0<h)(sp:0≤s):HasDerivAt (fun t=>B L t s) (bJet L h s) h:=
  (bn_jet L h s).fun_div (bd_jet L h s) (bd_pos lp hp sp).ne'
theorem actual_c_jet {L h s:ℝ}(lp:0<L)(hp:0<h)(sp:0≤s):HasDerivAt (fun t=>Ccoef L t s) (cJet L h s) h:=by
  have E:(fun t=>Ccoef L t s)=(fun t=>cn L t s/cd L t s):=by
    funext t
    unfold Ccoef cn cd bd
    congr 1
    ring
  rw [E]
  exact (cn_jet L h s).fun_div (cd_jet L h s) (cd_pos lp hp sp).ne' 
def deltaCart(L h x y U V:ℝ):ℝ:=
  bJet L h (x^2+y^2)*(U^2+V^2)+cJet L h (x^2+y^2)*(x*U+y*V)^2
theorem actual_cart_parameter {L h:ℝ}(lp:0<L)(hp:0<h)(x y U V:ℝ):
    HasDerivAt (fun t=>cartMetric L t x y U V) (deltaCart L h x y U V) h:=
  ((actual_b_jet lp hp (by positivity:0≤x^2+y^2)).mul_const (U^2+V^2)).add
    ((actual_c_jet lp hp (by positivity:0≤x^2+y^2)).mul_const ((x*U+y*V)^2))
theorem bJet_smooth {L h s:ℝ}(lp:0<L)(hp:0<h)(sp:0≤s):
    ContDiffAt ℝ ⊤ (bJet L h) s:=by
  have N:ContDiffAt ℝ ⊤ (fun t=>bnd L h t*bd L h t-bn L h t*bdd L h t) s:=by
    unfold bnd bd bn bdd;fun_prop
  have Q:ContDiffAt ℝ ⊤ (fun t=>(bd L h t)^2) s:=by unfold bd;fun_prop
  exact N.div Q (pow_ne_zero _ (bd_pos lp hp sp).ne')
theorem cJet_smooth {L h s:ℝ}(lp:0<L)(hp:0<h)(sp:0≤s):
    ContDiffAt ℝ ⊤ (cJet L h) s:=by
  have N:ContDiffAt ℝ ⊤ (fun t=>cnd L h t*cd L h t-cn L h t*cdd L h t) s:=by
    unfold cnd cd cn cdd bd bdd;fun_prop
  have Q:ContDiffAt ℝ ⊤ (fun t=>(cd L h t)^2) s:=by unfold cd bd;fun_prop
  exact N.div Q (pow_ne_zero _ (cd_pos lp hp sp).ne')
theorem actual_smooth_perturbation {L h:ℝ}(lp:0<L)(hp:0<h)(x y U V:ℝ):
    ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ=>deltaCart L h p.1 p.2 U V) (x,y):=by
  have S:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ=>p.1^2+p.2^2) (x,y):=by fun_prop
  have B:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ=>bJet L h (p.1^2+p.2^2)) (x,y):=by
    change ContDiffAt ℝ ⊤ (bJet L h ∘ (fun p:ℝ×ℝ=>p.1^2+p.2^2)) (x,y)
    exact (bJet_smooth lp hp (by positivity:0≤x^2+y^2)).comp (x,y) S
  have C:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ=>cJet L h (p.1^2+p.2^2)) (x,y):=by
    change ContDiffAt ℝ ⊤ (cJet L h ∘ (fun p:ℝ×ℝ=>p.1^2+p.2^2)) (x,y)
    exact (cJet_smooth lp hp (by positivity:0≤x^2+y^2)).comp (x,y) S
  have P:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ=>(p.1*U+p.2*V)^2) (x,y):=by fun_prop
  exact (B.mul contDiffAt_const).add (C.mul P)
theorem sphere_parameter(h s:ℝ):HasDerivAt (fun t:ℝ=>t^2+s) (2*h) h:=by simpa using ((hasDerivAt_id' h).pow 2).add_const s
theorem actual_nontrivial_sphere {h:ℝ}(hp:0<h):deriv (fun t:ℝ=>t^2+0) h≠0:=by
  rw [(sphere_parameter h 0).deriv];positivity
#print axioms actual_cart_parameter
#print axioms actual_smooth_perturbation
#print axioms actual_nontrivial_sphere
end AdS5CFT4.Gauge.SphericalBolt
