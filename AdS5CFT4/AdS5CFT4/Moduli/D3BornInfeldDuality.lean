import AdS5CFT4.Moduli.D3BornInfeldHamiltonian
/-! Classical Abelian Hamiltonian electric/magnetic duality in
orthonormal canonical variables, with the actual Hamiltonian gradients
rather than an arbitrary assignment of electric/magnetic responses.
The symmetry of this real DBI Hamiltonian is continuous SO(2); the
quantized (p,q) charge lattice and quantum IIB SL(2,Z) are separate. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld
open Real

def rotateD(d b:Vec)(θ:ℝ):Vec:=fun i=>cos θ*d i+sin θ*b i
def rotateB(d b:Vec)(θ:ℝ):Vec:=fun i=> -sin θ*d i+cos θ*b i

theorem K_cross(d b:Vec):K d b=1+sq d+sq b+sq (cross d b):=by
  rw [cross_identity]
  unfold K D
  ring
theorem rotation_norm(d b:Vec)(θ:ℝ):sq (rotateD d b θ)+sq (rotateB d b θ)=sq d+sq b:=by
  unfold rotateD rotateB sq dot
  linear_combination (d 0*d 0+d 1*d 1+d 2*d 2+b 0*b 0+b 1*b 1+b 2*b 2)*cos_sq_add_sin_sq θ
theorem rotation_cross(d b:Vec)(θ:ℝ):cross (rotateD d b θ) (rotateB d b θ)=cross d b:=by
  funext i;fin_cases i
  all_goals norm_num [cross,rotateD,rotateB]
  · linear_combination (d 1*b 2-d 2*b 1)*cos_sq_add_sin_sq θ
  · linear_combination (d 2*b 0-d 0*b 2)*cos_sq_add_sin_sq θ
  · linear_combination (d 0*b 1-d 1*b 0)*cos_sq_add_sin_sq θ
theorem actual_H_duality(d b:Vec)(θ:ℝ):ham (rotateD d b θ) (rotateB d b θ)=ham d b:=by
  have e:K (rotateD d b θ) (rotateB d b θ)=K d b:=by
    rw [K_cross,K_cross,rotation_cross]
    linarith [rotation_norm d b θ]
  unfold ham;rw [e]
theorem two_rotation_inverse(d b:Vec)(θ:ℝ):
    rotateD (rotateD d b θ) (rotateB d b θ) (-θ)=d ∧
    rotateB (rotateD d b θ) (rotateB d b θ) (-θ)=b:=by
  constructor <;> funext i <;>simp only [rotateD,rotateB,cos_neg,sin_neg]
  · linear_combination d i*cos_sq_add_sin_sq θ
  · linear_combination b i*cos_sq_add_sin_sq θ

def Hmag(d b:Vec):Vec:=electricFrom b d
theorem K_symm(d b:Vec):K d b=K b d:=by
  unfold K D sq dot
  ring
theorem K_along(d b v:Vec)(t:ℝ):K (path d v t) b=
    K d b+2*t*(D b*dot d v-dot d b*dot v b)+t^2*(D b*sq v-(dot v b)^2):=by
  unfold K D path sq dot;ring
theorem physical_ham_electric(d b v:Vec):
    HasDerivAt (fun t=>ham (path d v t) b) (dot (electricFrom d b) v) 0:=by
  have d₁:HasDerivAt (fun t:ℝ=>2*t*(D b*dot d v-dot d b*dot v b))
      (2*(D b*dot d v-dot d b*dot v b)) 0:=by
    apply (((hasDerivAt_id 0).const_mul 2).mul_const _).congr_deriv;ring
  have d₂:=((hasDerivAt_pow 2 (0:ℝ)).mul_const (D b*sq v-(dot v b)^2))
  have d₃:HasDerivAt (fun t=>K (path d v t) b) (2*(D b*dot d v-dot d b*dot v b)) 0:=by
    have j:=((d₁.const_add (K d b)).add d₂)
    convert j using 1
    · funext t;exact K_along d b v t
    · simp
  have j:=(d₃.sqrt (by rw [path_zero];exact (K_pos d b).ne')).sub_const 1
  apply j.congr_deriv
  rw [path_zero]
  unfold electricFrom dot
  ring
theorem physical_ham_magnetic(d b v:Vec):
    HasDerivAt (fun t=>ham d (path b v t)) (dot (Hmag d b) v) 0:=by
  have j:=physical_ham_electric b d v
  have e:(fun t=>ham d (path b v t))=fun t=>ham (path b v t) d:=by
    funext t;unfold ham;rw [K_symm d (path b v t)]
  rw [e];exact j

#print axioms actual_H_duality
#print axioms physical_ham_electric
#print axioms physical_ham_magnetic
end AdS5CFT4.Moduli.D3BornInfeld
