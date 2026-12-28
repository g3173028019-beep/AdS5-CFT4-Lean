import AdS5CFT4.Localization.MUVKernelNorm
import AdS5CFT4.Localization.DGWRankLattice
/-! # Actual (w,−w) modular covariance of each lattice cell
The real rank-N radial weight is exactly the earlier signed rational
candidate B_N. The all-rank physical equality to localized QFT is a
named conjecture/input, not a consequence of modularity.
-/
noncomputable section
open Complex Real UpperHalfPlane Matrix EisensteinSeries MeasureTheory Filter Set
open scoped MatrixGroups UpperHalfPlane Topology ComplexConjugate
namespace AdS5CFT4.Localization.MUV
open IIBR4Lattice DGWLattice
def angle(z:ℍ)(v:Lattice):ℂ:=(π/z.im:ℝ)*(star (eisSummand (-1) v z))^2
def angular(g:SL(2,ℤ))(z:ℍ):ℂ:=denom g z/(star (denom g z))
def latticeCell(w:ℕ)(z:ℍ)(v:Lattice)(t:ℝ):ℂ:=(t*angle z v)^w*Complex.exp (-(cost z v*t:ℝ))
theorem lattice_real(z:ℍ)(v:Lattice):eisSummand (-1) v z=plus (v 1) (v 0) z.re z.im:=by
  unfold eisSummand plus;norm_num
  obtain ⟨⟨x,y⟩,Y⟩:=z
  change (v 0:ℂ)*(⟨x,y⟩:ℂ)+v 1=_
  apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;>ring

theorem cost_real(z:ℍ)(v:Lattice)(t:ℝ):cost z v*t=Q (v 1) (v 0) t z.re z.im:=by
  rw [cost,lattice_real,plus_sq];unfold Q;ring
theorem angle_real(z:ℍ)(v:Lattice)(t:ℝ):
    (t:ℂ)*angle z v=L (v 1) (v 0) t z.re z.im:=by
  rw [angle,lattice_real,←minus_conj]
  unfold L scale;push_cast;ring
theorem cell_real(w:ℕ)(z:ℍ)(v:Lattice)(t:ℝ):
    latticeCell w z v t=cell w (v 1) (v 0) t z.re z.im:=by
  unfold latticeCell cell;rw [angle_real,cost_real,actual_chi]
theorem angular_norm(g:SL(2,ℤ))(z:ℍ):‖angular g z‖=1:=by
  unfold angular;rw [norm_div,show ‖star (denom g z)‖=‖denom g z‖ by simp,
    div_self (norm_ne_zero_iff.mpr (denom_ne_zero g z))]
theorem angle_cov(g:SL(2,ℤ))(z:ℍ)(v:Lattice):
    angle (g•z) v=angular g z*angle z (reindex g v):=by
  have D:=denom_ne_zero g z
  have S:star (denom g z)≠0:=by simpa using D
  have R:↑(Complex.normSq (denom g z))=denom g z*star (denom g z):=by
    exact (Complex.mul_conj _).symm
  unfold angle angular
  rw [ModularGroup.im_smul_eq_div_normSq,eisSummand_SL2_apply]
  rw [_root_.zpow_neg_one]
  change ((π/(z.im/Complex.normSq (denom g z)):ℝ):ℂ)*
      (star ((denom g z)⁻¹*eisSummand (-1) (v ᵥ* g) z))^2=_
  rw [star_mul',star_inv₀]
  push_cast;rw [R]
  field_simp [D,S,Complex.ofReal_ne_zero.mpr z.im_pos.ne'] <;>ring <;>rfl

theorem cell_cov(w:ℕ)(g:SL(2,ℤ))(z:ℍ)(v:Lattice)(t:ℝ):
    latticeCell w (g•z) v t=angular g z^w*latticeCell w z (reindex g v) t:=by
  unfold latticeCell
  rw [cov,angle_cov,show (t:ℂ)*(angular g z*angle z (reindex g v))=angular g z*((t:ℂ)*angle z (reindex g v)) by ring,mul_pow]
  ring
theorem cell_norm_bound(w:ℕ)(z:ℍ)(v:Lattice){t:ℝ}(T:0 ≤ t):
    ‖latticeCell w z v t‖≤weightBound w*Real.exp (-cost z v*t/2):=by
  rw [cell_real,neg_mul,cost_real]
  exact envelope _ _ _ _ _ _ T z.im_pos
#print axioms angle_cov
#print axioms cell_cov
end AdS5CFT4.Localization.MUV
