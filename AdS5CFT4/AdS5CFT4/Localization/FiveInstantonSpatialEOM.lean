import AdS5CFT4.Localization.BPSTConnection
/-! # Independent actual BPST spatial Yang–Mills equation
The original curvature and genuine directional derivatives are used
directly, not an assumed general Bianchi identity for symbolic jets.
The radial derivative cancels the true adjoint commutator. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.Localization.FiveInstanton
open BPSTConnection
open AdS4CFT3.OneLoop.Frame (eps)
theorem curvature_derivative{r:ℝ}(hr:0<r)(z:X)(a:Fin 3)(i j k:Fin 4):
    coordD k (fun x↦F r x a i j) z=
      16*r^2*z k/(D r z)^3*eta a i j:=by
  unfold coordD
  simp_rw [curvature hr,shift_D]
  have H:=((((hasDerivAt_id' (0:ℝ)).const_mul (2*z k)).const_add (D r z)).add
    ((hasDerivAt_id' (0:ℝ)).pow 2)).pow 2
  have K:=((hasDerivAt_const (x:=(0:ℝ)) (-4*r^2)).div H (by simpa using pow_ne_zero 2 (dpos hr z).ne')).mul_const (eta a i j)
  apply (K.congr_deriv ?_).deriv
  simp
  field_simp [(dpos hr z).ne'] <;> ring <;> simp
set_option maxHeartbeats 800000 in
private theorem eta_contraction(z:X)(a:Fin 3)(j:Fin 4):
    (∑i:Fin 4,∑b:Fin 3,∑c:Fin 3,eps a b c*ell b i z*eta c i j)=
      2*∑i:Fin 4,z i*eta a i j:=by
  fin_cases a <;>fin_cases j <;>
    norm_num [ell,eta,eps,Fin.ofNat,Fin.sum_univ_three,Fin.sum_univ_four] <;>ring
def spatialEOM(r:ℝ)(z:X)(a:Fin 3)(j:Fin 4):ℝ:=
    ∑i:Fin 4,(coordD i (fun x↦F r x a i j) z+
      ∑b:Fin 3,∑c:Fin 3,eps a b c*A r z b i*F r z c i j)
theorem actual_spatial_eom{r:ℝ}(hr:0<r)(z:X)(a:Fin 3)(j:Fin 4):
    spatialEOM r z a j=0:=by
  unfold spatialEOM
  simp_rw [curvature_derivative hr,curvature hr,A]
  have E(i:Fin 4):16*r^2*z i/(D r z)^3*eta a i j=
      (16*r^2/(D r z)^3)*(z i*eta a i j):=by ring
  have B(i:Fin 4)(b c:Fin 3):eps a b c*(2*ell b i z/D r z)*
      (-4*r^2/(D r z)^2*eta c i j)=
        (-8*r^2/(D r z)^3)*(eps a b c*ell b i z*eta c i j):=by ring
  simp_rw [E,B]
  rw [sum_add_distrib]
  simp_rw [←mul_sum]
  rw [eta_contraction]
  ring
#print axioms curvature_derivative
#print axioms actual_spatial_eom
end AdS5CFT4.Localization.FiveInstanton
