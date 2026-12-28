import AdS5CFT4.Perturbative.MagnonFusedCenters
/-! # The actual invariant crossed short-module singlet.
Crossing U→U⁻¹ sends the braided central character and energy to their
antipode values. In the same gauge a=1, the second module has explicitly
constructed nonunitary, negative-energy coefficients. The physical
crossing input is analytic continuation to that branch, not a claim
that negative energy is an actual positive-norm scattering state.
The two-state invariant amplitude is derived and checked against every
odd generator, rather than presumed as a representation label. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
set_option backward.isDefEq.respectTransparency false
def crossC (g u c:ℂ):ℂ:=u^2*dpar g u c/bpar g u
theorem cross_b (g u:ℂ) (U:u≠0):bpar g u⁻¹= -(bpar g u)/u^2:=by unfold bpar;field_simp [U] <;>ring
theorem cross_d (g u c:ℂ) (U:u≠0) (B:bpar g u≠0):
    dpar g u⁻¹ (crossC g u c)= -(bpar g u*c):=by
  rw [dpar,cross_b g u U,crossC]
  field_simp [U,B];unfold dpar;ring
theorem cross_shell (g u c:ℂ) (U:u≠0) (B:bpar g u≠0)
    (R:u^2*c*dpar g u c+bpar g u=0):
    (u⁻¹)^2*crossC g u c*dpar g u⁻¹ (crossC g u c)+bpar g u⁻¹=0:=by
  rw [cross_d g u c U B,cross_b g u U,crossC]
  field_simp [U,B]
  linear_combination -R
theorem cross_energy (g u c:ℂ) (U:u≠0) (B:bpar g u≠0):
    dpar g u⁻¹ (crossC g u c)+bpar g u⁻¹*crossC g u c= -(dpar g u c+bpar g u*c):=by
  rw [cross_d g u c U B,cross_b g u U,crossC];field_simp [U,B] <;>ring
def crossSinglet (b u:ℂ) (x y:Ix):ℂ:=
  if x.1=y.1 then (if x.1 then -u else b)*eps x.2 y.2 else 0
theorem singlet_nonzero (b u:ℂ) (U:u≠0):crossSinglet b u≠0:=by
  intro H
  have J:=congrFun (congrFun H (true,false)) (true,true)
  apply U;simpa [crossSinglet,eps,sg] using J
theorem cross_Q (g u c:ℂ) (U:u≠0) (i j:Bool):
    braided u (qmap 1 (bpar g u) i j) (qmap 1 (bpar g u⁻¹) i j) (crossSinglet (bpar g u) u)=0:=by
  rw [cross_b g u U]
  funext x y;rcases x with ⟨p,a⟩;rcases y with ⟨q,b⟩
  cases i <;>cases j <;>cases p <;>cases a <;>cases q <;>cases b <;>
    simp [braided,qmap,crossSinglet,sg,δ,eps] <;>field_simp [U] <;>ring
theorem cross_S (g u c:ℂ) (U:u≠0) (B:bpar g u≠0) (i j:Bool):
    braided u⁻¹ (smap c (dpar g u c) j i) (smap (crossC g u c) (dpar g u⁻¹ (crossC g u c)) j i)
      (crossSinglet (bpar g u) u)=0:=by
  rw [cross_d g u c U B,crossC]
  funext x y;rcases x with ⟨p,a⟩;rcases y with ⟨q,b⟩
  cases i <;>cases j <;>cases p <;>cases a <;>cases q <;>cases b <;>
    simp [braided,smap,crossSinglet,sg,δ,eps] <;>field_simp [U,B] <;>ring
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.cross_shell
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.cross_Q
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.cross_S
