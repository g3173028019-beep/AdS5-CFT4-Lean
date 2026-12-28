import AdS5CFT4.Localization.InstantonChi
import AdS5CFT4.Protected.RoundFiveMoments
import AdS4CFT3.SphereInvariance
/-! # The χ_AB complex coordinates identify the actual two S⁵ angular Hilbert spaces
Reuse the old dimension-free Haar-on-sphere isometry lemma (not an old
physical dictionary). The isometry is the *specified* six SO(6) coordinates
paired in the actual auxiliary χ_AB matrix, rather than an abstract equivalence. -/
open Real Matrix MeasureTheory
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.InstantonComplexSphere
open AdS5CFT4.Moduli AdS5CFT4.Protected AdS4CFT3.SphereInvariance InstantonChi
def pack (x:D3Transverse) : RoundFive.T:=WithLp.toLp 2 ![pair x 0 1,pair x 2 3,pair x 4 5]
def unpack (v:RoundFive.T):D3Transverse:=WithLp.toLp 2 ![(v 0).re,(v 0).im,(v 1).re,(v 1).im,(v 2).re,(v 2).im]
private theorem rpart (x:D3Transverse) (i j:Fin 6): (pair x i j).re=x i := by simp [pair]
private theorem ipart (x:D3Transverse) (i j:Fin 6): (pair x i j).im=x j := by simp [pair]
def iso : D3Transverse ≃ₗᵢ[ℝ] RoundFive.T where
  toFun:=pack
  invFun:=unpack
  left_inv x:=by ext i;fin_cases i <;>simp [pack,unpack,PiLp.toLp_apply,rpart,ipart]
  right_inv y:=by ext i;fin_cases i <;>simp [pack,unpack,PiLp.toLp_apply,pair,Complex.re_add_im]
  map_add' x y:=by ext i;fin_cases i <;>simp [pack,pair,PiLp.toLp_apply,PiLp.add_apply] <;>ring
  map_smul' r x:=by ext i;fin_cases i <;>simp [pack,pair,PiLp.toLp_apply,PiLp.smul_apply,Complex.real_smul] <;>ring
  norm_map' x:=by
    have Q:‖pack x‖^2=‖x‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2,EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_three,Fin.sum_univ_six,Complex.sq_norm,Complex.normSq_apply,pack,PiLp.toLp_apply]
      norm_num [rpart,ipart];ring
    change ‖pack x‖=‖x‖
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp Q
def image:=onSphere iso
theorem area_transport : MeasurePreserving image sphereMeasure RoundFive.angular := angular_preserving iso
/-- In particular the two-sphere notation is not concealing different angular normalizations. -/
theorem harmonic_gram {d:ℕ} (a b:RoundFive.Ex) (h:RoundFive.deg a+RoundFive.deg b=2*d):
    (Real.pi:ℂ)⁻¹^3*(∫s:FiveSphere,RoundFive.flatPair a b (image s).val ∂sphereMeasure)=
      (2:ℂ)/(d+2).factorial*(if a=b then (Gaussian.multiplicity a:ℂ) else 0) := by
  rw [←RoundFive.coordinate_pair a b h];unfold RoundFive.mean;congr 1
  exact area_transport.integral_comp image.measurableEmbedding (fun s ↦RoundFive.flatPair a b s.val)
#print axioms area_transport
#print axioms harmonic_gram
end AdS5CFT4.Localization.InstantonComplexSphere

