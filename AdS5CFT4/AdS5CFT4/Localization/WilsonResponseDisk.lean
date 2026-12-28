import AdS5CFT4.Localization.WilsonPositivePoleSeries
import AdS5CFT4.Localization.WilsonZeroPhysical
/-! The exact weak-coupling convergence disk of the nonconstant part of the
actual SU(N) logarithmic Wilson derivative. Each label is one true simple
root, and the physical coupling distance is the correctly scaled root. -/
noncomputable section
open Real Complex Finset Filter Polynomial
namespace AdS5CFT4.Localization.WilsonZeros
def rootSet(n:ℕ):Finset ℂ:=⟨(cp n).roots,(roots_exact n).2.1⟩
def sPole(n:ℕ)(r:ℂ):ℝ:=-r.re/scale n
theorem rootSet_card(n:ℕ):(rootSet n).card=n:=(roots_exact n).1
theorem sPole_pos(n:ℕ){r:ℂ}(R:r∈rootSet n):0<sPole n r:=by
  unfold sPole
  exact div_pos (neg_pos.mpr ((roots_exact n).2.2 r R).2) (scale_pos n)
theorem root_scale_eq(n:ℕ){r:ℂ}(R:r∈rootSet n):(scale n:ℂ)*(sPole n r:ℂ)=-r:=by
  have H: r=(r.re:ℂ):=by
    apply Complex.ext <;> simp [(roots_exact n).2.2 r R]
  unfold sPole
  have S:(scale n:ℂ)≠0:=by exact_mod_cast (scale_pos n).ne'
  push_cast;rw [H];field_simp [S] <;> simp
theorem inside_nonzero {n:ℕ}{z:ℂ}(Z:∀r∈rootSet n,‖z‖<sPole n r):W n z≠0:=by
  intro H
  have P: value n ((scale n:ℂ)*z)=0:=(W_zero_iff n z).mp H
  have R:(scale n:ℂ)*z∈rootSet n:=(mem_roots (cp_ne n)).mpr P
  have C:=root_scale_eq n R
  have S:(scale n:ℂ)≠0:=by exact_mod_cast (scale_pos n).ne'
  have J:(sPole n ((scale n:ℂ)*z):ℂ)=-z:=by
    apply mul_left_cancel₀ S
    rw [C,mul_neg]
  have K:=congrArg (fun w:ℂ↦‖w‖) J
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sPole_pos _ R),norm_neg] at K
  exact (lt_irrefl _) ((Z _ R).trans_eq K)
theorem derivative_sum {n:ℕ}{z:ℂ}(H:W n z≠0):
    deriv (W n) z/W n z-(coeffSU n:ℂ)=∑r∈rootSet n,1/(z+(sPole n r:ℂ)):=by
  rw [logderiv_sum H,add_sub_cancel_left]
  change (scale n:ℂ)*(∑r∈rootSet n,1/((scale n:ℂ)*z-r))=_
  rw [mul_sum]
  apply sum_congr rfl;intro r R
  have J:=root_scale_eq n R
  have S:(scale n:ℂ)≠0:=by exact_mod_cast (scale_pos n).ne'
  have F:(scale n:ℂ)*z-r=(scale n:ℂ)*(z+(sPole n r:ℂ)):=by rw [mul_add,J,sub_eq_add_neg]
  rw [F,one_div,mul_inv_rev,mul_left_comm,mul_inv_cancel₀ S,mul_one,one_div]
theorem actual_series {n:ℕ}{z:ℂ}(Z:∀r∈rootSet n,‖z‖<sPole n r):
    HasSum (poleTerm (rootSet n) (sPole n) z) (deriv (W n) z/W n z-(coeffSU n:ℂ)):=by
  rw [derivative_sum (inside_nonzero Z)]
  exact sum_series (rootSet n) (sPole n) (fun r R↦sPole_pos n R) Z
theorem sharp_disk(n:ℕ)(z:ℂ):
    Summable (poleTerm (rootSet n) (sPole n) z)↔∀r∈rootSet n,‖z‖<sPole n r:=
  exact_disk (rootSet n) (sPole n) (fun r R↦sPole_pos n R) z
theorem physical_radius {n:ℕ}(N:0<n):
    ∃r∈rootSet n,0<sPole n r∧
      ∀z:ℂ,Summable (poleTerm (rootSet n) (sPole n) z)↔‖z‖<sPole n r:=by
  have H:(rootSet n).Nonempty:=card_pos.mp (by rw [rootSet_card];exact N)
  obtain ⟨r,R,M⟩:=exists_min_image (rootSet n) (sPole n) H
  refine ⟨r,R,sPole_pos n R,?_⟩
  intro z;rw [sharp_disk]
  exact ⟨fun K↦K r R,fun K i I0↦K.trans_le (M i I0)⟩
#print axioms actual_series
#print axioms physical_radius
end AdS5CFT4.Localization.WilsonZeros
