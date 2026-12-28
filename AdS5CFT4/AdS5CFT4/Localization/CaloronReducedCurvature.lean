import AdS5CFT4.Localization.CaloronHolonomy
/-! Genuine 4-dimensional Euclidean contraction and topological
wedge in the selected embedded SU(2) reduced Prasad–Sommerfield
jet. Coordinates ordered (compact time, three spatial directions).
Use the source's color convention Tr(T_aT_b)=δ_ab/2, and self-dual
orientation e=B (for historical PS B=-DΦ, static F_{0i}=-D_iΦ).
No Cartesian composed-field reduction is silently assumed here. -/
noncomputable section
open Real Finset Matrix
namespace AdS5CFT4.Localization.Caloron
abbrev V3:=Fin 3→ℝ

def field(e b:V3):Matrix (Fin 4) (Fin 4) ℝ:=
  !![0,e 0,e 1,e 2;
     -e 0,0,b 2,-b 1;
     -e 1,-b 2,0,b 0;
     -e 2,b 1,-b 0,0]
def normSq(v:V3):ℝ:=∑i:Fin 3,v i^2
def dot(v w:V3):ℝ:=∑i:Fin 3,v i*w i
def contract(F:Matrix (Fin 4) (Fin 4) ℝ):ℝ:=∑i:Fin 4,∑j:Fin 4,(F i j)^2
def wedgeSquare(F:Matrix (Fin 4) (Fin 4) ℝ):ℝ:=
  2*(F 0 1*F 2 3-F 0 2*F 1 3+F 0 3*F 1 2)
theorem actual_contract(e b:V3):contract (field e b)=2*(normSq e+normSq b):=by
  norm_num [field,contract,normSq,Fin.sum_univ_succ];ring
theorem actual_wedge(e b:V3):wedgeSquare (field e b)=2*dot e b:=by
  norm_num [field,wedgeSquare,dot,Fin.sum_univ_succ];ring

def actionDensity(g:ℝ)(e b:Fin 3→V3):ℝ:=
  (∑a:Fin 3,contract (field (e a) (b a)))/(4*g)
def pontryaginDensity(e b:Fin 3→V3):ℝ:=
  (∑a:Fin 3,wedgeSquare (field (e a) (b a)))/(16*π^2)
def magNorm(b:Fin 3→V3):ℝ:=∑a:Fin 3,normSq (b a)
theorem selfdual_densities(g:ℝ)(b:Fin 3→V3):
    actionDensity g b b=magNorm b/g ∧
    pontryaginDensity b b=magNorm b/(8*π^2):=by
  have D(v:V3):dot v v=normSq v:=by simp [dot,normSq,pow_two]
  simp_rw [actionDensity,pontryaginDensity,actual_contract,actual_wedge,D]
  constructor
  · unfold magNorm
    simp [Fin.sum_univ_succ]
    by_cases G:g=0
    · simp [G]
    · field_simp [G] <;>ring
  · unfold magNorm
    simp [Fin.sum_univ_succ]
    ring

def tensor(n:V3)(A C:ℝ)(a i:Fin 3):ℝ:=
  -(A*n i*n a+C*((if i=a then 1 else 0)-n i*n a))
theorem tensor_norm(n:V3)(A C:ℝ):
    magNorm (tensor n A C)=A^2*(normSq n)^2+2*A*C*(normSq n-(normSq n)^2)+C^2*(3-2*normSq n+(normSq n)^2):=by
  norm_num [tensor,magNorm,normSq,Fin.sum_univ_succ]
  ring
theorem normalized_tensor(n:V3)(N:normSq n=1)(A C:ℝ):
    magNorm (tensor n A C)=A^2+2*C^2:=by
  rw [tensor_norm,N];ring

def psK(v r:ℝ):ℝ:=v*r/sinh (v*r)
def psH(v r:ℝ):ℝ:=v*cosh (v*r)/sinh (v*r)-1/r
def psA(v r:ℝ):ℝ:=(1-psK v r^2)/r^2
def psC(v r:ℝ):ℝ:=psH v r*psK v r/r
def psDensity(v r:ℝ):ℝ:=(psA v r)^2+2*(psC v r)^2
def psField(v r:ℝ)(n:V3):Fin 3→V3:=tensor n (psA v r) (psC v r)
def radialDirection(θ φ:ℝ):V3:=![sin θ*cos φ,sin θ*sin φ,cos θ]
theorem direction_unit(θ φ:ℝ):normSq (radialDirection θ φ)=1:=by
  norm_num [normSq,radialDirection,Fin.sum_univ_succ]
  calc
    _=sin θ^2*(sin φ^2+cos φ^2)+cos θ^2:=by ring
    _=1:=by rw [sin_sq_add_cos_sq,mul_one,sin_sq_add_cos_sq]

theorem actual_ps_densities(v r g θ φ:ℝ):
    actionDensity g (psField v r (radialDirection θ φ)) (psField v r (radialDirection θ φ))=psDensity v r/g ∧
    pontryaginDensity (psField v r (radialDirection θ φ)) (psField v r (radialDirection θ φ))=psDensity v r/(8*π^2):=by
  have H:=selfdual_densities g (psField v r (radialDirection θ φ))
  unfold psField at H
  rw [normalized_tensor _ (direction_unit θ φ)] at H
  exact H

#print axioms actual_contract
#print axioms actual_wedge
#print axioms actual_ps_densities
end AdS5CFT4.Localization.Caloron
