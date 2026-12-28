import AdS5CFT4.SUSY.RankGraphMass
import AdS5CFT4.SUSY.RankNormalOpen
import AdS5CFT4.Protected.CommonKernelMass
/-! Selected displacement Δ4 in AdS4. Real translated graph source
δX=yφ; hence the actual non-normalizable φ branch is y⁻¹.
Use the independently integrated three-dimensional source-kernel
mass and separated canonical scalar flux, not an AdS5 prefactor.
Standard Dirichlet holographic response prescription is input.
No distributional contact terms reconstructed. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankGraphNormal
open MeasureTheory Filter Set Real
open scoped Topology
open AdS5CFT4.Protected.Witten (kernelMass kernelShape E kernelMass_gamma)
open AdS5CFT4.SUSY.RankNormal (actualK)
theorem actual_mass3:kernelMass 3 4=π^2/8:=by
 have H:=kernelMass_gamma 3 (d:=4) (by norm_num)
 norm_num at H
 have G:Gamma (5/2)=3*sqrt π/4:=by
  rw [show (5/2:ℝ)=3/2+1 by norm_num,Gamma_add_one (by norm_num),
    show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq]
  ring
 rw [G,
  show (3/2:ℝ)=1+1/2 by ring,Real.rpow_add pi_pos,Real.rpow_one,←sqrt_eq_rpow] at H
 rw [H,show π*sqrt π*(3*sqrt π/4)=3*π*(sqrt π)^2/4 by ring,sq_sqrt pi_pos.le]
 ring
def unitShape3(x:E 3):ℝ:=(8/π^2)*kernelShape 3 4 x
theorem actual_unit_source:(∫x:E 3,unitShape3 x)=1:=by
 unfold unitShape3
 rw [integral_const_mul,show (∫x:E 3,kernelShape 3 4 x)=kernelMass 3 4 from rfl,actual_mass3]
 field_simp [pi_ne_zero] <;>ring
def kernel(q z:ℝ):ℝ:=(8/π^2)*z^4/(q+z^2)^4
lemma kernel_jet(q:ℝ){z:ℝ}(Z:0<z)(Q:0<q+z^2):
 HasDerivAt (kernel q) (kernel q z*(4/z-8*z/(q+z^2))) z:=by
 have F:HasDerivAt (fun z:ℝ=>(8/π^2)*z^4) ((8/π^2)*(4*z^3)) z:=by
  simpa using (hasDerivAt_pow 4 z).const_mul (8/π^2)
 have D:HasDerivAt (fun z:ℝ=>(q+z^2)^4) (4*(q+z^2)^3*(2*z)) z:=by
  have H:=((hasDerivAt_pow 2 z).const_add q).pow 4
  change HasDerivAt (fun z:ℝ=>(q+z^2)^4) _ z at H
  simpa using H
 unfold kernel
 apply (F.div D (pow_ne_zero 4 Q.ne')).congr_deriv
 field_simp [Z.ne',Q.ne'] <;>ring
def separatedFlux(K q z:ℝ):ℝ:=
 K*(z⁻¹*deriv (kernel q) z-deriv (fun x:ℝ=>x⁻¹) z*kernel q z)/z^2
theorem exact_separatedFlux(K q:ℝ){z:ℝ}(Z:0<z)(Q:0<q):
 separatedFlux K q z=K*(8/π^2)/(q+z^2)^4*(5-8*z^2/(q+z^2)):=by
 rw [separatedFlux,(kernel_jet q Z (by positivity)).deriv,(hasDerivAt_inv Z.ne').deriv,kernel]
 field_simp [Z.ne',show q+z^2≠0 by positivity] <;>ring
theorem separated_displacement(K:ℝ){q:ℝ}(Q:0<q):
 Tendsto (separatedFlux K q) (𝓝[>] 0) (𝓝 (40*K/(π^2*q^4))) :=by
 have C:ContinuousAt (fun z:ℝ=>K*(8/π^2)/(q+z^2)^4*(5-8*z^2/(q+z^2))) 0:=by
  fun_prop (disch:=simp [Q.ne'])
 have L:=C.continuousWithinAt.tendsto (s:=Ioi 0)
 simp at L
 rw [show K*(8/π^2)/q^4*5=40*K/(π^2*q^4) by ring] at L
 apply L.congr'
 filter_upwards [self_mem_nhdsWithin] with z Z
 exact (exact_separatedFlux K q Z Q).symm
#print axioms actual_mass3
#print axioms actual_unit_source
#print axioms exact_separatedFlux
#print axioms separated_displacement
end AdS5CFT4.SUSY.RankGraphNormal
