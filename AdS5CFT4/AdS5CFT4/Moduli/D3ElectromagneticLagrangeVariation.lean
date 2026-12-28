import AdS5CFT4.Moduli.D3ElectromagneticConstitutive
/-! Variation of the original determinant Lagrangian in genuinely
independent electric and magnetic directions. Its magnetic response
is exactly the independently measured Hamiltonian gradient after
the true electric Legendre inversion, including the axion term. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld
open Real UpperHalfPlane
open scoped UpperHalfPlane

def magneticForce(e b:Vec):Vec:=fun i=>(b i-dot e b*e i)/sqrt (radicand e b)

theorem normalized_L_joint_jet {e b:Vec}(h:0<radicand e b)(u v:Vec):
    HasDerivAt (fun t=>lagrangian (path e u t) (path b v t))
      (dot (displacement e b) u-dot (magneticForce e b) v) 0:=by
  have R:=(((square_path_derivative b v).const_add 1).sub (square_path_derivative e u)).sub ((dot_joint_derivative e b u v).pow 2)
  have R':HasDerivAt (fun t=>radicand (path e u t) (path b v t))
      (2*(dot b v-dot e u-dot e b*(dot u b+dot e v))) 0:=by
    convert R using 1
    · funext t;rfl
    · simp only [path_zero];ring
  have p:0<radicand (path e u 0) (path b v 0):=by simpa [path_zero] using h
  apply ((R'.sqrt p.ne').const_sub 1).congr_deriv
  simp only [path_zero]
  unfold displacement electricNumerator magneticForce dot
  ring

theorem D_displacement_readback {e b:Vec}(h:0<radicand e b):
    D (displacement e b)=D b*(1+(dot e b)^2)/radicand e b:=by
  let s:=sqrt (radicand e b)
  have sp:0<s:=sqrt_pos.mpr h
  have ss:s^2=radicand e b:=sq_sqrt h.le
  rw [←ss]
  change 1+sq (fun i=>(e i+dot e b*b i)/s)=D b*(1+(dot e b)^2)/s^2
  simp only [radicand,D,sq,dot] at ss ⊢
  field_simp [sp.ne']
  linear_combination ss

theorem dot_symmetrical(e b:Vec):dot e b=dot b e:=by unfold dot;ring

theorem true_magnetic_readback {e b:Vec}(h:0<radicand e b):Hmag (displacement e b) b=magneticForce e b:=by
  funext i
  unfold Hmag electricFrom magneticForce
  rw [K_symm b (displacement e b),sqrt_K_displacement h,D_displacement_readback h,
    dot_symmetrical b (displacement e b),displacement_dot h]
  unfold displacement electricNumerator
  have ss:(sqrt (radicand e b))^2=radicand e b:=sq_sqrt h.le
  field_simp [(sqrt_pos.mpr h).ne',(Dpos b).ne',h.ne']
  rw [ss]
  ring

theorem actual_physical_magnetic_readback {y:ℝ}(yp:0<y)(χ:ℝ){e b:Vec}(h:0<einsteinRad y e b)(i:Fin 3):
    physicalMagFrom y χ (canonicalD y χ e b) b i=
      sqrt y*magneticForce (scale (sqrt y) e) (scale (sqrt y) b) i-χ*e i:=by
  unfold physicalMagFrom
  rw [canonical_left_inverse yp χ h,reducedD_canonical yp,true_magnetic_readback h]

theorem original_L_joint_variation {y:ℝ}(yp:0<y)(χ:ℝ){e b:Vec}(h:0<einsteinRad y e b)(u v:Vec):
    HasDerivAt (fun t=>einsteinLag y χ (path e u t) (path b v t))
      (dot (canonicalD y χ e b) u-dot (physicalMagFrom y χ (canonicalD y χ e b) b) v) 0:=by
  have H:(fun t=>einsteinLag y χ (path e u t) (path b v t))=
    fun t=>lagrangian (path (scale (sqrt y) e) (scale (sqrt y) u) t)
      (path (scale (sqrt y) b) (scale (sqrt y) v) t)+χ*dot (path e u t) (path b v t):=by
    funext t;rw [einsteinLag,path_scale,path_scale]
  rw [H]
  apply ((normalized_L_joint_jet h (scale (sqrt y) u) (scale (sqrt y) v)).add
    ((dot_joint_derivative e b u v).const_mul χ)).congr_deriv
  unfold dot
  rw [actual_physical_magnetic_readback yp χ h,actual_physical_magnetic_readback yp χ h,actual_physical_magnetic_readback yp χ h]
  unfold canonicalD scale;ring

theorem actual_rawD3_joint_variation {y α:ℝ}(yp:0<y)(ap:0<α)(χ:ℝ){e b:Vec}(h:0<einsteinRad y e b)(u v:Vec):
    HasDerivAt (fun t=>rawD3 α y χ (path e u t) (path b v t))
      (μ3 α*(dot (canonicalD y χ e b) u-dot (physicalMagFrom y χ (canonicalD y χ e b) b) v)) 0:=by
  simp_rw [actual_frame_lagrangian yp ap]
  exact (original_L_joint_variation yp χ h u v).const_mul _
#print axioms normalized_L_joint_jet
#print axioms true_magnetic_readback
#print axioms actual_rawD3_joint_variation
end AdS5CFT4.Moduli.D3BornInfeld
