import AdS5CFT4.SUSY.FiniteSchurOPEPacket
/-! The phase-independent normalized physical OPE-square flow at
any interior coupling. The actual derivative uses the three
horizontal spectral connections, plus the direct renormalized
tensor insertion. Imaginary eigenvector phase connections cancel
exactly from the physical square. -/
noncomputable section
open BigOperators Matrix Filter
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K]
  [DecidableEq I][DecidableEq J][DecidableEq K]

def horizontalOPEjet(T:ℝ→OPETensor I J K)(dT:OPETensor I J K)
    (u:ℝ→Option I→ℂ)(v:ℝ→Option J→ℂ)(w:ℝ→Option K→ℂ)(t:ℝ):ℂ:=
  triRead dT (u t) (v t) (w t)+
  triRead (T t) (horizontalVec u t) (v t) (w t)+
  triRead (T t) (u t) (horizontalVec v t) (w t)+
  triRead (T t) (u t) (v t) (horizontalVec w t)

def totalStatePhase(u:ℝ→Option I→ℂ)(v:ℝ→Option J→ℂ)(w:ℝ→Option K→ℂ)(t:ℝ):ℂ:=
  star (statePhase u t)+statePhase v t+statePhase w t

theorem actual_horizontal_OPE_read(T:ℝ→OPETensor I J K)(dT:OPETensor I J K)
    (u:ℝ→Option I→ℂ)(v:ℝ→Option J→ℂ)(w:ℝ→Option K→ℂ)(t:ℝ):
    localOPEjet T dT u v w t=horizontalOPEjet T dT u v w t+
      totalStatePhase u v w t*localOPE T u v w t:=by
  unfold localOPEjet horizontalOPEjet totalStatePhase localOPE
  rw [horizontal_split u t,horizontal_split v t,horizontal_split w t,
    tri_bra_add,tri_mid_add,tri_right_add,tri_bra_smul,tri_mid_smul,tri_right_smul]
  ring

lemma actual_complex_normSq_jet(f:ℝ→ℂ)(d:ℂ)(t:ℝ)(H:HasDerivAt f d t):
    HasDerivAt (fun u=>Complex.normSq (f u)) (2*(star (f t)*d).re) t:=by
  have A:HasDerivAt (fun u=>(f u).re) d.re t:=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t H
  have B:HasDerivAt (fun u=>(f u).im) d.im t:=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t H
  convert (A.pow 2).add (B.pow 2) using 1
  · funext u
    simp [Complex.normSq_apply,pow_two]
  · simp [Complex.star_def,Complex.mul_re]
    ring

theorem actual_physical_OPE_flow(T:ℝ→OPETensor I J K)(dT:OPETensor I J K)
    (u:ℝ→Option I→ℂ)(v:ℝ→Option J→ℂ)(w:ℝ→Option K→ℂ)(t:ℝ)
    (D:∀i j k,HasDerivAt (fun s=>T s i j k) (dT i j k) t)
    (U:∀i,DifferentiableAt ℝ (fun s=>u s i) t)
    (V:∀j,DifferentiableAt ℝ (fun s=>v s j) t)
    (W:∀k,DifferentiableAt ℝ (fun s=>w s k) t)
    (Nu:∀ᶠ s in 𝓝 t,normVecSq (u s)=1)
    (Nv:∀ᶠ s in 𝓝 t,normVecSq (v s)=1)
    (Nw:∀ᶠ s in 𝓝 t,normVecSq (w s)=1):
    HasDerivAt (fun s=>Complex.normSq (localOPE T u v w s))
      (2*(star (localOPE T u v w t)*horizontalOPEjet T dT u v w t).re) t:=by
  have P:(totalStatePhase u v w t).re=0:=by
    unfold totalStatePhase
    simp [Complex.star_def,actual_state_phase_imaginary u t Nu U,
      actual_state_phase_imaginary v t Nv V,actual_state_phase_imaginary w t Nw W]
  have J:=actual_complex_normSq_jet _ _ t (actual_local_OPE_jet T dT u v w t D U V W)
  rw [actual_horizontal_OPE_read] at J
  convert J using 1
  simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.add_re,Complex.add_im,P,zero_mul,zero_sub,zero_add]
  ring

#print axioms actual_horizontal_OPE_read
#print axioms actual_physical_OPE_flow
end AdS5CFT4.SUSY.FiniteSchur
