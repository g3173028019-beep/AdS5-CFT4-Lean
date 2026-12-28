import AdS5CFT4.Localization.CoulombTorusLattice
/-! Exact covariance of the shifted torus center Z as well as
the full two-dimensional lattice, with the same SL(2,Z) integer
bijection as the unshifted Eisenstein mathematics. This is the
actual rank-four coefficient Eq.(17) of Dorey's selected
Coulomb-branch supervertex, not a modular assertion about all QFT. -/
noncomputable section
open Real Complex UpperHalfPlane EisensteinSeries Matrix
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.Localization.CoulombTorus
open IIBR4Lattice (Lattice reindex)

theorem period_transport(A:SL(2,ℤ))(τ:ℍ)(v:Lattice):
    period (A•τ) v=period τ (reindex A v)/denom A τ:=by
  have H:=eisSummand_SL2_apply (-1) v A τ
  simp only [eisSummand,neg_neg,zpow_one,_root_.zpow_neg_one] at H
  change period (A•τ) v=(denom A τ)⁻¹*period τ (reindex A v) at H
  rw [H,div_eq_mul_inv,mul_comm]

theorem shifted_transport(A:SL(2,ℤ))(τ:ℍ)(Z:ℂ)(v:Lattice):
    Z/denom A τ-period (A•τ) v=(Z-period τ (reindex A v))/denom A τ:=by
  rw [period_transport,sub_div]

theorem den_transport(A:SL(2,ℤ))(τ:ℍ)(a b:ℝ)(Z:ℂ)(v:Lattice):
    den (A•τ) a b (Z/denom A τ) v=den τ a b Z (reindex A v):=by
  have D:0 < ‖denom A τ‖:=norm_pos_iff.mpr (denom_ne_zero A τ)
  unfold den
  rw [shifted_transport,norm_div,ModularGroup.im_smul_eq_div_normSq,←Complex.sq_norm,div_pow]
  field_simp [D.ne',τ.im_pos.ne']
  <;>ring

theorem modular(p:ℕ)(A:SL(2,ℤ))(τ:ℍ)(a b:ℝ)(Z:ℂ):
    sum p (A•τ) a b (Z/denom A τ)=sum p τ a b Z:=by
  unfold sum term
  simp_rw [den_transport]
  exact (reindex A).tsum_eq (term p τ a b Z)

def actualF(τ:ℍ)(β v g:ℝ)(Z:ℂ):ℝ:=
  ∑'i:Lattice,1/(β*v/g+g/(16*π^2*β)*‖Z-period τ i‖^2)^7

theorem physical_shape(τ:ℍ){β g:ℝ}(P:0 < β)(G:g=4*π/τ.im)(v:ℝ)(Z:ℂ):
    actualF τ β v g Z=sum 7 τ (β*v/g) (1/(4*π*β)) Z:=by
  unfold actualF sum term den
  congr 1
  funext i
  rw [G]
  congr 2
  field_simp [P.ne',pi_ne_zero,τ.im_pos.ne']
  <;>ring

theorem physical_modular(A:SL(2,ℤ))(τ:ℍ){β g:ℝ}(P:0 < β)(G:g=4*π/τ.im)(v:ℝ)(Z:ℂ):
    actualF (A•τ) β (‖denom A τ‖^2*v) (‖denom A τ‖^2*g) (Z/denom A τ)=actualF τ β v g Z:=by
  have D:0 < ‖denom A τ‖:=norm_pos_iff.mpr (denom_ne_zero A τ)
  have H:‖denom A τ‖^2*g=4*π/(A•τ).im:=by
    rw [G,ModularGroup.im_smul_eq_div_normSq,←Complex.sq_norm]
    field_simp [D.ne',τ.im_pos.ne']
    <;>ring
  rw [physical_shape (A•τ) P H,physical_shape τ P G]
  have E:β*(‖denom A τ‖^2*v)/(‖denom A τ‖^2*g)=β*v/g:=by
    rw [G];field_simp [D.ne',τ.im_pos.ne',pi_ne_zero]
  rw [E,modular]

#print axioms period_transport
#print axioms modular
#print axioms physical_modular
end AdS5CFT4.Localization.CoulombTorus
