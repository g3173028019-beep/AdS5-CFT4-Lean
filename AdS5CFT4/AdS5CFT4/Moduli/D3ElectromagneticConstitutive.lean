import AdS5CFT4.Moduli.D3ElectromagneticModular
/-! The actual two Hamiltonian gradients of the arbitrary-angle
D3 Legendre density at constant axio-dilaton. First differentiate
along genuinely simultaneous electric and magnetic paths; the
magnetic derivative includes the axion shift of the electric
canonical momentum. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld
open Real UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

theorem dot_joint_path(d b u v:Vec)(t:ℝ):dot (path d u t) (path b v t)=
    dot d b+t*(dot u b+dot d v)+t^2*dot u v:=by unfold dot path;ring

theorem dot_joint_derivative(d b u v:Vec):HasDerivAt (fun t=>dot (path d u t) (path b v t))
    (dot u b+dot d v) 0:=by
  have L:=((hasDerivAt_id (0:ℝ)).mul_const (dot u b+dot d v)).const_add (dot d b)
  have Q:=((hasDerivAt_pow 2 (0:ℝ)).mul_const (dot u v))
  have H:=L.add Q
  convert H using 1
  · funext t;exact dot_joint_path d b u v t
  · simp

theorem square_path_derivative(d u:Vec):HasDerivAt (fun t=>sq (path d u t)) (2*dot d u) 0:=by
  apply (dot_joint_derivative d d u u).congr_deriv
  unfold dot;ring

def Kprime(d b u v:Vec):ℝ:=
    2*(D b*dot d u-dot d b*dot u b+D d*dot b v-dot d b*dot d v)

theorem joint_K_gradient(d b u v:Vec):HasDerivAt (fun t=>K (path d u t) (path b v t)) (Kprime d b u v) 0:=by
  let Dd:=(square_path_derivative d u).const_add 1
  let Db:=(square_path_derivative b v).const_add 1
  let X:=(dot_joint_derivative d b u v).pow 2
  have H:=(Db.mul Dd).sub X
  convert H using 1
  · funext t;rfl
  · simp only [path_zero]
    unfold Kprime D sq
    ring

theorem normalized_ham_joint_gradient(d b u v:Vec):HasDerivAt (fun t=>ham (path d u t) (path b v t))
    (dot (electricFrom d b) u+dot (Hmag d b) v) 0:=by
  have h:0<K (path d u 0) (path b v 0):=K_pos _ _
  apply (((joint_K_gradient d b u v).sqrt h.ne').sub_const 1).congr_deriv
  simp only [path_zero]
  unfold Hmag Kprime electricFrom dot
  rw [K_symm b d]
  ring

theorem shifted_joint_path(y χ:ℝ)(d b u v:Vec)(t:ℝ):
    reducedD y χ (path d u t) (path b v t)=path (reducedD y χ d b) (reducedD y χ u v) t:=by
  funext i;unfold reducedD chargeShift scale path;ring

def physicalMagFrom(y χ:ℝ)(d b:Vec):Vec:=fun i=>sqrt y*Hmag (reducedD y χ d b) (scale (sqrt y) b) i-
    χ*physicalEFrom y χ d b i

theorem actual_tau_joint_gradient(τ:ℍ)(d b u v:Vec):
    HasDerivAt (fun t=>tauHam τ (path d u t) (path b v t))
      (dot (physicalEFrom τ.im τ.re d b) u+dot (physicalMagFrom τ.im τ.re d b) v) 0:=by
  have F:(fun t=>tauHam τ (path d u t) (path b v t))=
    fun t=>ham (path (reducedD τ.im τ.re d b) (reducedD τ.im τ.re u v) t)
      (path (scale (sqrt τ.im) b) (scale (sqrt τ.im) v) t):=by
    funext t;rw [tauHam,einsteinHam,shifted_joint_path,path_scale]
  rw [F]
  apply (normalized_ham_joint_gradient (reducedD τ.im τ.re d b) (scale (sqrt τ.im) b)
    (reducedD τ.im τ.re u v) (scale (sqrt τ.im) v)).congr_deriv
  unfold physicalMagFrom physicalEFrom dot reducedD chargeShift scale
  ring

theorem doublet_path(M:SL(2,ℤ))(d b u v:Vec)(t:ℝ):
    ED M (path d u t) (path b v t)=path (ED M d b) (ED M u v) t ∧
    MB M (path d u t) (path b v t)=path (MB M d b) (MB M u v) t:=by
  constructor <;>funext i <;>simp only [ED,MB,path] <;>ring

theorem actual_modular_gradient_pair(M:SL(2,ℤ))(τ:ℍ)(d b u v:Vec):
    dot (physicalEFrom τ.im τ.re d b) u+dot (physicalMagFrom τ.im τ.re d b) v=
      dot (physicalEFrom (M • τ:ℍ).im (M • τ:ℍ).re (ED M d b) (MB M d b)) (ED M u v)+
      dot (physicalMagFrom (M • τ:ℍ).im (M • τ:ℍ).re (ED M d b) (MB M d b)) (MB M u v):=by
  have H:(fun t=>tauHam τ (path d u t) (path b v t))=
    fun t=>tauHam (M • τ) (path (ED M d b) (ED M u v) t) (path (MB M d b) (MB M u v) t):=by
    funext t
    rw [←(doublet_path M d b u v t).1,←(doublet_path M d b u v t).2,exact_Einstein_H_SL2Z]
  have h:=actual_tau_joint_gradient τ d b u v
  rw [H] at h
  exact h.unique (actual_tau_joint_gradient (M • τ) (ED M d b) (MB M d b) (ED M u v) (MB M u v))

def unitVec(i:Fin 3):Vec:=fun j=>if j=i then 1 else 0

theorem dot_unit(v:Vec)(i:Fin 3):dot v (unitVec i)=v i:=by fin_cases i <;>simp [dot,unitVec]

theorem dot_doublet_left(M:SL(2,ℤ))(w:Vec)(i:Fin 3):
    dot w (ED M (unitVec i) 0)=(M 0 0:ℤ)*w i ∧ dot w (MB M (unitVec i) 0)=(M 1 0:ℤ)*w i:=by
  constructor <;>fin_cases i <;>norm_num [dot,unitVec,ED,MB] <;>ring

theorem dot_doublet_right(M:SL(2,ℤ))(w:Vec)(i:Fin 3):
    dot w (ED M 0 (unitVec i))=(M 0 1:ℤ)*w i ∧ dot w (MB M 0 (unitVec i))=(M 1 1:ℤ)*w i:=by
  constructor <;>fin_cases i <;>norm_num [dot,unitVec,ED,MB] <;>ring

/-- The actual constitutive pair is the contragredient modular
doublet. This is a differentiated consequence of the real DBI
Legendre Hamiltonian invariance, not a linear Maxwell approximation. -/
theorem actual_constitutive_SL2Z(M:SL(2,ℤ))(τ:ℍ)(d b:Vec)(i:Fin 3):
    let e:=physicalEFrom τ.im τ.re d b i
    let g:=physicalMagFrom τ.im τ.re d b i
    let e':=physicalEFrom (M • τ:ℍ).im (M • τ:ℍ).re (ED M d b) (MB M d b) i
    let g':=physicalMagFrom (M • τ:ℍ).im (M • τ:ℍ).re (ED M d b) (MB M d b) i
    e'=(M 1 1:ℤ)*e-(M 1 0:ℤ)*g ∧ g'= -(M 0 1:ℤ)*e+(M 0 0:ℤ)*g:=by
  dsimp only
  let e:=physicalEFrom τ.im τ.re d b
  let g:=physicalMagFrom τ.im τ.re d b
  let e':=physicalEFrom (M • τ:ℍ).im (M • τ:ℍ).re (ED M d b) (MB M d b)
  let g':=physicalMagFrom (M • τ:ℍ).im (M • τ:ℍ).re (ED M d b) (MB M d b)
  have H:=actual_modular_gradient_pair M τ d b (unitVec i) 0
  have J:=actual_modular_gradient_pair M τ d b 0 (unitVec i)
  change dot e (unitVec i)+dot g 0=dot e' (ED M (unitVec i) 0)+dot g' (MB M (unitVec i) 0) at H
  change dot e 0+dot g (unitVec i)=dot e' (ED M 0 (unitVec i))+dot g' (MB M 0 (unitVec i)) at J
  have Z(w:Vec):dot w 0=0:=by simp [dot]
  rw [dot_unit,Z,add_zero,(dot_doublet_left M e' i).1,(dot_doublet_left M g' i).2] at H
  rw [dot_unit,Z,zero_add,(dot_doublet_right M e' i).1,(dot_doublet_right M g' i).2] at J
  have detZ:M 0 0*M 1 1-M 0 1*M 1 0=1:=by simpa only [Matrix.det_fin_two] using M.det_coe
  have hdet:((M 0 0:ℤ):ℝ)*((M 1 1:ℤ):ℝ)-((M 0 1:ℤ):ℝ)*((M 1 0:ℤ):ℝ)=1:=by exact_mod_cast detZ
  change e' i=(M 1 1:ℤ)*e i-(M 1 0:ℤ)*g i ∧ g' i= -(M 0 1:ℤ)*e i+(M 0 0:ℤ)*g i
  constructor
  · linear_combination -(M 1 1:ℤ)*H+(M 1 0:ℤ)*J-e' i*hdet
  · linear_combination (M 0 1:ℤ)*H-(M 0 0:ℤ)*J-g' i*hdet
#print axioms actual_tau_joint_gradient
#print axioms actual_constitutive_SL2Z
end AdS5CFT4.Moduli.D3BornInfeld
