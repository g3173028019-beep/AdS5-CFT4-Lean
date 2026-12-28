import AdS5CFT4.Perturbative.O6HoleStrongGamma
/-! The genuine O(6) scalar Γ factor removes the apparent
pole at u=i in the rational flavor tensor, inside the
relativistic physical strip 0<Im u<2. Construct and prove
holomorphic extensions of the three tensor coefficients,
rather than treating Mathlib's totalized division at a pole
as a physical finite value. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Holes
open Complex

def regularX(w:ℂ):ℂ:=
  -numerator w*invG (1-w)*invG (1/2+w)*invG (3/4-w)*invG (5/4+w)

def regularScalar(z:ℂ):ℂ:=(I/4)*regularX (wCoord z)

theorem scalarX_factor(w:ℂ):scalarX w=(1/4+w)*regularX w:=by
  rw [scalar_inverse_form,inverse_rec (1/4+w)]
  unfold regularX
  rw [show 1/4+w+1=5/4+w by ring]
  ring

theorem scalar_factor(z:ℂ):strongScalar z=(z-I)*regularScalar z:=by
  unfold strongScalar regularScalar
  rw [scalarX_factor]
  have H:1/4+wCoord z=(z-I)*(I/4):=by
    unfold wCoord
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [H]
  ring

theorem gamma_diff_right(z:ℂ)(Z:0<z.re):DifferentiableAt ℂ Gamma z:=
  differentiableAt_Gamma z (fun m=>by
    intro H;rw [H] at Z
    norm_num at Z
    linarith [show (0:ℝ)≤m by positivity])

theorem regularX_diff(w:ℂ)(A: -1/2<w.re)(B:w.re<0):
    DifferentiableAt ℂ regularX w:=by
  have N:DifferentiableAt ℂ numerator w:=by
    unfold numerator
    have G1:0<(1+w).re:=by simp;linarith
    have G2:0<(1/2-w).re:=by norm_num;linarith
    have G3:0<(3/4+w).re:=by norm_num;linarith
    have G4:0<(1/4-w).re:=by norm_num;linarith
    have D1: DifferentiableAt ℂ (fun w=>Gamma (1+w)) w:=
      (gamma_diff_right _ G1).comp w (by fun_prop)
    have D2: DifferentiableAt ℂ (fun w=>Gamma (1/2-w)) w:=
      (gamma_diff_right _ G2).comp w (by fun_prop)
    have D3: DifferentiableAt ℂ (fun w=>Gamma (3/4+w)) w:=
      (gamma_diff_right _ G3).comp w (by fun_prop)
    have D4: DifferentiableAt ℂ (fun w=>Gamma (1/4-w)) w:=
      (gamma_diff_right _ G4).comp w (by fun_prop)
    exact (((D1.mul D2).mul D3).mul D4)
  have G:Differentiable ℂ invG:=differentiable_one_div_Gamma
  have D1:DifferentiableAt ℂ (fun w=>invG (1-w)) w:=G.differentiableAt.comp w (by fun_prop)
  have D2:DifferentiableAt ℂ (fun w=>invG (1/2+w)) w:=G.differentiableAt.comp w (by fun_prop)
  have D3:DifferentiableAt ℂ (fun w=>invG (3/4-w)) w:=G.differentiableAt.comp w (by fun_prop)
  have D4:DifferentiableAt ℂ (fun w=>invG (5/4+w)) w:=G.differentiableAt.comp w (by fun_prop)
  exact ((((N.neg.mul D1).mul D2).mul D3).mul D4)

theorem w_re(z:ℂ):(wCoord z).re= -z.im/4:=by simp [wCoord,Complex.mul_re,Complex.div_ofNat_re]

theorem regularScalar_diff(z:ℂ)(A:0<z.im)(B:z.im<2):
    DifferentiableAt ℂ regularScalar z:=by
  have D:=regularX_diff (wCoord z) (by rw [w_re];linarith) (by rw [w_re];linarith)
  exact (D.comp z (show DifferentiableAt ℂ wCoord z by unfold wCoord;fun_prop)).const_mul _

def extA(z:ℂ):ℂ:=z*regularScalar z
def extB(z:ℂ):ℂ:= -I*regularScalar z
def extC(z:ℂ):ℂ:=I*z/(z-2*I)*regularScalar z

theorem original_coefficients(z:ℂ)(A:z≠I)(B:z≠2*I):
    strongScalar z*z/(z-I)=extA z ∧
      strongScalar z*(-I)/(z-I)=extB z ∧
      strongScalar z*I*z/((z-I)*(z-2*I))=extC z:=by
  rw [scalar_factor]
  unfold extA extB extC
  refine ⟨?_,?_,?_⟩ <;>
    field_simp [sub_ne_zero.mpr A,sub_ne_zero.mpr B] <;> ring

set_option maxHeartbeats 800000 in
theorem physical_strip_holomorphic(z:ℂ)(A:0<z.im)(B:z.im<2):
    DifferentiableAt ℂ extA z ∧ DifferentiableAt ℂ extB z ∧
      DifferentiableAt ℂ extC z:=by
  have H:=regularScalar_diff z A B
  have N:z-2*I≠0:=by intro E;have F:=congrArg Complex.im E;norm_num at F;linarith
  refine ⟨differentiableAt_id.mul H,H.const_mul _,?_⟩
  unfold extC
  have P:DifferentiableAt ℂ (fun y:ℂ=>I*y/(y-2*I)) z:=by
    exact (differentiableAt_id.const_mul I).div (differentiableAt_id.sub_const _) N
  change DifferentiableAt ℂ (fun y=>I*y/(y-2*I)*regularScalar y) z
  exact P.mul H

theorem exact_scalar_zero:strongScalar I=0:=by rw [scalar_factor,sub_self,zero_mul]

#print axioms original_coefficients
#print axioms physical_strip_holomorphic
#print axioms exact_scalar_zero
end AdS5CFT4.Perturbative.O6Holes
