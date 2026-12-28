import AdS5CFT4.Gauge.RNDiracFlux
/-! Literal 5d metric determinant and Dirac adjoint in the chosen
mostly-plus convention. The original radial densitized current
equals the conserved two-component flux; orientation overall is
fixed by using barψ=ψ†Γ_t. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNDirac
open Real Complex Matrix AdS5CFT4.SUSY.SchurKK
def gram(ell b z:ℝ):Matrix Ix Ix ℝ:=fun i j=>induced ell b z i j
theorem true_gram(ell b z:ℝ):gram ell b z=Matrix.diagonal (fun i=>eta i*(scale ell b z i)^2):=by
  ext i j
  unfold gram induced viel
  simp [Matrix.diagonal,ite_mul,mul_ite]
  split_ifs <;>simp_all <;>ring
theorem true_volume {ell b z:ℝ}(ep:0<ell)(bp:0<b)(zp:0<z):
    Real.sqrt (-(gram ell b z).det)=ell^2*b^3/z^2:=by
  have D:(gram ell b z).det= -(ell^2*b^3/z^2)^2:=by
    rw [true_gram,Matrix.det_diagonal]
    norm_num [Fin.prod_univ_succ,eta,scale]
    ring
  rw [D,neg_neg,Real.sqrt_sq_eq_abs,abs_of_pos (by positivity)]

def originalDiracRadial(ell b z:ℝ)(u:V4):ℂ:=
    (Real.sqrt (-(gram ell b z).det):ℂ)*(invViel ell b z 0 0:ℂ)*
      ∑i:Spin,star (u i)*((gamma 4*gamma 0)*ᵥu) i
theorem embed_pair(s:Fin 2)(u v:V2):
    (∑i:Spin,star (embed s u i)*embed s v i)=∑i:Fin 2,star (u i)*v i:=by
  fin_cases s <;>norm_num [Fintype.sum_sum_type,Fin.sum_univ_two,embed]
theorem actual_radial_adjoint(s:Fin 2)(u:V2):
    (∑i:Spin,star (embed s u i)*((gamma 4*gamma 0)*ᵥembed s u) i)= -fluxBilinear u:=by
  rw [←Matrix.mulVec_mulVec,radial_embed,time_embed,embed_pair]
  norm_num [fluxBilinear,radial2,time2,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring
theorem exact_flux_dictionary {ell b z:ℝ}(ep:0<ell)(bp:0<b)(zp:0<z)(s:Fin 2)(u:V2):
    originalDiracRadial ell b z (embed s u)=radialFlux ell b z u:=by
  unfold originalDiracRadial radialFlux
  rw [true_volume ep bp zp,actual_radial_adjoint]
  simp [invViel,scale]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ep.ne',Complex.ofReal_ne_zero.mpr zp.ne']
  ring_nf <;>simp
#print axioms true_volume
#print axioms actual_radial_adjoint
#print axioms exact_flux_dictionary
end AdS5CFT4.Gauge.RNDirac
