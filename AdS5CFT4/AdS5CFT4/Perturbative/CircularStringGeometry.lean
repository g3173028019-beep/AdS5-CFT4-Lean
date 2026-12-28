import AdS5CFT4.Perturbative.PenroseGlobalFrame

/-! # A genuinely extended equal-spin closed string in AdS₅ × S⁵

Embed the two rotating complex planes into the same six-dimensional round
sphere used by the D3 throat and the global timelike geodesic into its AdS
quadric. Both isometric plane radii are 1/√2. True coordinate derivatives
solve the normal constrained sigma-model Euler–Lagrange equation; both
independent Virasoro constraints are evaluated on their induced metric. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CircularString
open Real Penrose
open scoped BigOperators
set_option linter.unusedSimpArgs false
def rad : ℝ := Real.sqrt (1/2)
theorem rad_sq : rad^2=1/2:=Real.sq_sqrt (by norm_num)

def wave (a b θ : ℝ) := a*cos θ+b*sin θ
def inPlane (j : Fin 4) : ℝ := if j=0 ∨ j=1 then 1 else -1
def alpha (j : Fin 4) : ℝ := if j=0 ∨ j=2 then rad else 0
def beta (j : Fin 4) : ℝ := if j=1 ∨ j=3 then rad else 0
def angle (ω m t s : ℝ) (j : Fin 4) := ω*t+inPlane j*m*s
def X (ω m t s : ℝ) : Four := fun j=>wave (alpha j) (beta j) (angle ω m t s j)
def V (ω m t s dt ds : ℝ) : Four := fun j=>(ω*dt+inPlane j*m*ds)*
  wave (beta j) (-alpha j) (angle ω m t s j)

theorem curve_wave (a b z u c : ℝ) :
    HasDerivAt (fun v=>wave a b (u*v+c)) (u*wave b (-a) (u*z+c)) z := by
  have A : HasDerivAt (fun v : ℝ=>u*v+c) u z := by simpa using ((hasDerivAt_id z).const_mul u).add_const c
  convert (A.cos.const_mul a).add (A.sin.const_mul b) using 1 <;> first | rfl | (unfold wave;ring)

theorem tau_deriv (ω m t s : ℝ) (j : Fin 4) :
    HasDerivAt (fun t=>X ω m t s j) (V ω m t s 1 0 j) t := by
  simpa [X,V,angle] using curve_wave (alpha j) (beta j) t ω (inPlane j*m*s)

theorem sigma_deriv (ω m t s : ℝ) (j : Fin 4) :
    HasDerivAt (fun s=>X ω m t s j) (V ω m t s 0 1 j) s := by
  simpa [X,V,angle,add_comm] using curve_wave (alpha j) (beta j) s (inPlane j*m) (ω*t)

theorem normal_equation (ω m t s : ℝ) (j : Fin 4) :
    deriv (fun u=>deriv (fun z=>X ω m z s j) u) t -
    deriv (fun u=>deriv (fun z=>X ω m t z j) u) s = -(ω^2-m^2)*X ω m t s j := by
  simp_rw [fun u=> (tau_deriv ω m u s j).deriv,fun u=>(sigma_deriv ω m t u j).deriv]
  have tD: HasDerivAt (fun u=>V ω m u s 1 0 j)
      (ω*(ω*wave (-alpha j) (-beta j) (angle ω m t s j))) t := by
    simpa [V,angle] using (curve_wave (beta j) (-alpha j) t ω (inPlane j*m*s)).const_mul ω
  have sD: HasDerivAt (fun u=>V ω m t u 0 1 j)
      ((inPlane j*m)*((inPlane j*m)*wave (-alpha j) (-beta j) (angle ω m t s j))) s := by
    simpa [V,angle,add_comm] using (curve_wave (beta j) (-alpha j) s (inPlane j*m) (ω*t)).const_mul (inPlane j*m)
  rw [tD.deriv,sD.deriv]
  simp only [X,wave]
  by_cases h : j=0 ∨ j=1 <;> simp [inPlane,h] <;> ring

theorem X_closed (ω t s : ℝ) (m : ℤ) : X ω m t (s+2*π)=X ω m t s := by
  funext j
  by_cases h : j=0 ∨ j=1
  · simp only [X,angle,inPlane,h,ite_true,one_mul,mul_add,wave,←add_assoc,
      Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]
  · have M : -((m:ℤ):ℝ)=((-m:ℤ):ℝ) := by simp
    simp only [X,angle,inPlane,h,ite_false,neg_one_mul,M,mul_add,wave,←add_assoc,
      Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

theorem X_length (ω m t s : ℝ) : d4 (X ω m t s) (X ω m t s)=1 := by
  simp [d4,Fin.sum_univ_four,X,alpha,beta,angle,inPlane,wave]
  calc
    _=2*rad^2 := by linear_combination rad^2*((Real.sin_sq_add_cos_sq (ω*t+m*s))+
        (Real.sin_sq_add_cos_sq (ω*t-m*s)))
    _=1 := by rw [rad_sq];norm_num

/-- The actual S⁵ embedding in the D3 six-dimensional transverse space. -/
def spherical (ω m t s : ℝ) := sixEucl 0 0 (X ω m t s)
theorem actual_sphere (ω m t s : ℝ) : inner ℝ (spherical ω m t s) (spherical ω m t s)=1 := by
  rw [spherical,sixEucl_pair]
  simp only [zero_mul,zero_add,X_length]

theorem sphere_induced (ω m t s dt ds et es : ℝ) :
    d4 (V ω m t s dt ds) (V ω m t s et es)=ω^2*dt*et + m^2*ds*es := by
  simp [d4,Fin.sum_univ_four,V,alpha,beta,angle,inPlane,wave]
  calc
    _=rad^2*((ω*dt+m*ds)*(ω*et+m*es)+(ω*dt-m*ds)*(ω*et-m*es)) := by
      linear_combination rad^2*(ω*dt+m*ds)*(ω*et+m*es)*(Real.sin_sq_add_cos_sq (ω*t+m*s))
        +rad^2*(ω*dt-m*ds)*(ω*et-m*es)*(Real.sin_sq_add_cos_sq (ω*t-m*s))
    _=_ := by rw [rad_sq];ring

def center (κ t : ℝ) := sixAmb (cos (κ*t)) (sin (κ*t)) 0
def centerV (κ t dt : ℝ) := sixAmb (-(κ*dt)*sin (κ*t)) (κ*dt*cos (κ*t)) 0
theorem center_unit (κ t : ℝ) : amb (center κ t) (center κ t)= -1 := by
  simp [center,sixAmb_pair,d4]
  linear_combination -(Real.sin_sq_add_cos_sq (κ*t))
theorem center_induced (κ t a b : ℝ) : amb (centerV κ t a) (centerV κ t b)= -(κ^2*a*b) := by
  simp [centerV,sixAmb_pair,d4]
  linear_combination -(κ^2*a*b)*(Real.sin_sq_add_cos_sq (κ*t))

def pullback (κ ω m t s dt ds et es : ℝ) :=
  amb (centerV κ t dt) (centerV κ t et) +
    inner ℝ (sixEucl 0 0 (V ω m t s dt ds)) (sixEucl 0 0 (V ω m t s et es))

theorem metric_row (κ ω m t s dt ds et es : ℝ) :
    pullback κ ω m t s dt ds et es=(ω^2-κ^2)*dt*et+m^2*ds*es := by
  simp [pullback,center_induced,sixEucl_pair,sphere_induced];ring

theorem virasoro (κ ω m t s : ℝ) :
    pullback κ ω m t s 1 0 0 1=0 ∧
    (pullback κ ω m t s 1 0 1 0+pullback κ ω m t s 0 1 0 1=0 ↔ κ^2=ω^2+m^2) := by
  simp [metric_row];constructor <;> intro h <;> linarith

end AdS5CFT4.Perturbative.CircularString
#print axioms AdS5CFT4.Perturbative.CircularString.normal_equation
#print axioms AdS5CFT4.Perturbative.CircularString.virasoro
