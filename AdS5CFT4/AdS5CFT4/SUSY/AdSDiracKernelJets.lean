import AdS5CFT4.SUSY.AdSDiracKernelClifford
/-! Literally differentiate the Euclidean Dirac bulk-to-boundary
kernel along each coordinate line, not assigned radial jets.
The scalar factor is z^Δ (z²+|x−y|²)^(-Δ−1/2). -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurKK
open Matrix Finset Real
set_option backward.isDefEq.respectTransparency false
def shiftCoord(X:EC)(i:Fin 5)(t:ℝ):EC:=fun j=>X j+if j=i then t else 0
lemma shift_zero(X:EC)(i:Fin 5):shiftCoord X i 0=X:=by funext j;simp [shiftCoord]
theorem radius_shift(X:EC)(i:Fin 5)(t:ℝ):
 radiusSq (shiftCoord X i t)=radiusSq X+2*X i*t+t^2:=by
 unfold radiusSq
 have H(j:Fin 5):(shiftCoord X i t j)^2=(X j)^2+(if j=i then 2*X i*t+t^2 else 0):=by
  by_cases E:j=i
  · subst j;simp [shiftCoord];ring
  · simp [shiftCoord,E]
 simp_rw [H]
 rw [sum_add_distrib,sum_ite_eq']
 simp
 ring
theorem slash_shift(X:EC)(i:Fin 5)(t:ℝ):
 eslash (shiftCoord X i t)=eslash X+(t:ℂ) • Γ i:=by
 unfold eslash
 have E(j:Fin 5):((shiftCoord X i t j:ℝ):ℂ) • Γ j=(X j:ℂ) • Γ j+
   (if j=i then (t:ℂ) • Γ i else 0):=by
  by_cases H:j=i
  · subst j;simp [shiftCoord,add_smul]
  · simp [shiftCoord,H]
 simp_rw [E]
 rw [sum_add_distrib,sum_ite_eq']
 simp
theorem actual_z_deriv(X:EC)(i:Fin 5):
 HasDerivAt (fun t:ℝ=>shiftCoord X i t 0) (δ i 0) 0:=by
 have H:=((hasDerivAt_id (0:ℝ)).const_mul (δ i 0)).const_add (X 0)
 convert H using 1
 · funext t
   by_cases E:i=0 <;>simp [shiftCoord,δ,E,eq_comm]
 · simp
theorem actual_radius_deriv(X:EC)(i:Fin 5):
 HasDerivAt (fun t:ℝ=>radiusSq (shiftCoord X i t)) (2*X i) 0:=by
 have H:=(((hasDerivAt_id (0:ℝ)).const_mul (2*X i)).add ((hasDerivAt_id (0:ℝ)).pow 2)).const_add (radiusSq X)
 convert H using 1
 · funext t;rw [radius_shift];simp only [Pi.add_apply,Pi.pow_apply,id_eq];ring
 · norm_num
def kernelFactor(a:ℝ)(X:EC):ℝ:=(X 0)^a*(radiusSq X)^(-a-1/2)
def factorSlope(a:ℝ)(X:EC)(i:Fin 5):ℝ:=
 (a*δ i 0/(X 0)-(2*a+1)*X i/radiusSq X)*kernelFactor a X
theorem actual_factor_deriv(a:ℝ)(X:EC)(h:0<X 0)(i:Fin 5):
 HasDerivAt (fun t:ℝ=>kernelFactor a (shiftCoord X i t)) (factorSlope a X i) 0:=by
 have Q:=radiusSq_pos X h
 have A:HasDerivAt (fun t:ℝ=>(shiftCoord X i t 0)^a)
   (δ i 0*a*(X 0)^(a-1)) 0:=by
  simpa only [shift_zero] using (actual_z_deriv X i).rpow_const (p:=a)
    (Or.inl (by rw [shift_zero];exact h.ne'))
 have B:HasDerivAt (fun t:ℝ=>(radiusSq (shiftCoord X i t))^(-a-1/2))
   ((2*X i)*(-a-1/2)*(radiusSq X)^((-a-1/2)-1)) 0:=by
  simpa only [shift_zero] using (actual_radius_deriv X i).rpow_const (p:=-a-1/2)
    (Or.inl (by rw [shift_zero];exact Q.ne'))
 have E:=A.mul B
 simp only [shift_zero] at E
 convert E using 1
 · rfl
 · unfold factorSlope kernelFactor
   rw [Real.rpow_sub_one h.ne',Real.rpow_sub_one Q.ne']
   ring
def diracNumerator(X:EC):Mat:=eslash X*sourceProj
def diracKernel(a:ℝ)(X:EC):Mat:=kernelFactor a X • diracNumerator X
theorem numerator_shift(X:EC)(i:Fin 5)(t:ℝ):
 diracNumerator (shiftCoord X i t)=diracNumerator X+t • (Γ i*sourceProj):=by
 unfold diracNumerator
 rw [slash_shift,add_mul,Matrix.smul_mul]
 rfl
theorem actual_numerator_deriv(X:EC)(i:Fin 5)(a b:Spin):
 HasDerivAt (fun t:ℝ=>diracNumerator (shiftCoord X i t) a b) ((Γ i*sourceProj) a b) 0:=by
 have E:=((hasDerivAt_id (0:ℝ)).smul_const ((Γ i*sourceProj) a b)).const_add (diracNumerator X a b)
 convert E using 1
 · funext t;rw [numerator_shift];rfl
 · simp
def kernelSlope(a:ℝ)(X:EC)(i:Fin 5):Mat:=
 factorSlope a X i • diracNumerator X+kernelFactor a X • (Γ i*sourceProj)
theorem actual_kernel_deriv(a:ℝ)(X:EC)(h:0<X 0)(i:Fin 5)(j k:Spin):
 HasDerivAt (fun t:ℝ=>diracKernel a (shiftCoord X i t) j k) (kernelSlope a X i j k) 0:=by
 have E:=(actual_factor_deriv a X h i).fun_smul (actual_numerator_deriv X i j k)
 simpa only [shift_zero,diracKernel,kernelSlope,Matrix.add_apply,Matrix.smul_apply,add_comm] using E
#print axioms radius_shift
#print axioms slash_shift
#print axioms actual_factor_deriv
#print axioms actual_kernel_deriv
end AdS5CFT4.SUSY.SchurKK
