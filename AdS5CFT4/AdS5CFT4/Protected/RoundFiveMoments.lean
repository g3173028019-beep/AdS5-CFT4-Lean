import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import AdS5CFT4.Protected.AdjointGaussian
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.Isometry

/-! # Genuine round S⁵ and Gaussian-coordinate moments
The six real Cartesian directions are three complex coordinates. Their
ordinary Euclidean surface measure is `volume.toSphere`, not a postulated
Wick pairing. The radial proof is adapted from 4/3's HarmonicNorm, with
real dimension six and radial density r⁵, not the seven-sphere density.
The one complex coordinate kernel integral is shared verbatim with 4/3.
-/
noncomputable section
namespace AdS5CFT4.Protected.RoundFive
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
open AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments (kernel gaussian_monomial_overlap)
abbrev T := EuclideanSpace ℂ (Fin 3)
abbrev S := Metric.sphere (0:T) 1
def angular : Measure S := (volume:Measure T).toSphere
instance : IsFiniteMeasure angular:=inferInstanceAs (IsFiniteMeasure ((volume:Measure T).toSphere))
abbrev Ex := Fin 3 →₀ ℕ
def deg (a:Ex):ℕ:=∑i,a i
def mean (F:S→ℂ):ℂ:=(Real.pi:ℂ)⁻¹^3 * ∫s,F s ∂angular
theorem dimension : Module.finrank ℝ T = 6 := by rw [finrank_real_of_complex T]; simp [T]
def coords : (Fin 3 → ℂ) ≃L[ℝ] T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).symm
private theorem coord_mass : (∫ v:Fin 3→ℂ,Real.exp (-(‖coords v‖^2)))=Real.pi^3:=by
  have sep (v:Fin 3→ℂ):Real.exp (-(‖coords v‖^2))=∏i,Real.exp (-(‖v i‖^2)):=by
    change Real.exp (-(‖WithLp.toLp 2 v‖^2))=_
    rw [PiLp.norm_sq_eq_of_L2,← Finset.sum_neg_distrib,Real.exp_sum]
  simp_rw [sep]
  rw [integral_fintype_prod_volume_eq_prod (fun (_:Fin 3) (z:ℂ)=>Real.exp (-(‖z‖^2)))]
  have h:=AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments.radial_integral 0
  simp [AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments.radial] at h
  simp [h]

theorem coords_preserving : MeasurePreserving coords := by
  let μ := Measure.map coords (volume : Measure (Fin 3 → ℂ))
  let ν := (volume : Measure T)
  let c := Measure.addHaarScalarFactor μ ν
  have hμ : μ = c • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  have hfun (f : T → ℝ) :
      (∫ x : Fin 3 → ℂ, f (coords x)) = (c : ℝ) * ∫ x : T, f x := by
    calc
      _ = ∫ x, f x ∂μ := (integral_map_equiv coords.toHomeomorph.toMeasurableEquiv f).symm
      _ = _ := by rw [hμ, integral_smul_nnreal_measure]; rfl
  have h:=hfun (fun x=>Real.exp (-(‖x‖^2)))
  have hz := GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=T) (b:=1) zero_lt_one
  rw [dimension] at hz
  norm_num at hz
  rw [coord_mass,hz] at h
  have one:(c:ℝ)=1:=by nlinarith [pow_pos Real.pi_pos 3]
  have one':c=1:=NNReal.coe_injective (by simpa using one)
  exact ⟨coords.continuous.measurable,by change μ=ν;rw [hμ,one',one_smul]⟩

def flatPair (a b:Ex) (x:T):ℂ:=conj (Gaussian.wave a (fun i=>x i))*Gaussian.wave b (fun i=>x i)
def raw (x:T):ℂ:=Real.exp (-(‖x‖^2))
theorem flat_integral (a b:Ex):
 (∫x:T,flatPair a b x*raw x)=(Real.pi:ℂ)^3*(if a=b then (Gaussian.multiplicity a:ℂ) else 0):=by
  classical
  rw [← coords_preserving.integral_comp coords.toHomeomorph.measurableEmbedding]
  have sep (x:Fin 3→ℂ):flatPair a b (coords x)*raw (coords x)=∏i,kernel (a i) (b i) (x i):=by
    unfold flatPair raw Gaussian.wave
    change conj (∏i,x i^a i)*(∏i,x i^b i)*(Real.exp (-(‖WithLp.toLp 2 x‖^2)):ℂ)=_
    rw [PiLp.norm_sq_eq_of_L2,← Finset.sum_neg_distrib,Real.exp_sum,Complex.ofReal_prod,map_prod]
    simp only [kernel,Finset.prod_mul_distrib]
  simp_rw [sep]
  rw [integral_fintype_prod_volume_eq_prod (fun (i:Fin 3) (z:ℂ)=>kernel (a i) (b i) z)]
  simp_rw [gaussian_monomial_overlap]
  by_cases e:a=b
  · subst b;simp [Gaussian.multiplicity,Finset.prod_mul_distrib]
  · obtain ⟨i,hi⟩:∃i,a i≠b i:=by simpa [Finsupp.ext_iff] using e
    rw [if_neg e,mul_zero,Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
theorem radial_weight (n : ℕ) :
    (∫ r : Ioi (0:ℝ), (r.val)^(2*n) * Real.exp (-(r.val^2)) ∂Measure.volumeIoiPow 5) =
      ((n+2).factorial:ℝ)/2 := by
  have gaussian_radial (m : ℕ) :
      (∫ r in Ioi (0:ℝ),r^(2*m+1)*Real.exp (-(r^2)))=(m.factorial:ℝ)/2 := by
    have h:=integral_rpow_mul_exp_neg_rpow (p:=2) (q:=((2*m+1:ℕ):ℝ))
      (by norm_num) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
    simp only [Real.rpow_natCast,Real.rpow_two] at h
    rw [show (((2*m+1:ℕ):ℝ)+1)/2=(m:ℝ)+1 by push_cast;ring,Real.Gamma_nat_eq_factorial] at h
    simpa [Real.rpow_natCast,Real.rpow_two,div_eq_mul_inv,mul_comm] using h
  rw [Measure.volumeIoiPow]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,integral_subtype_comap measurableSet_Ioi
    (fun a:ℝ=>Real.toNNReal (a^5) • (a^(2*n)*Real.exp (-(a^2))))]
  rotate_left
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal
  rw [←gaussian_radial (n+2)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr=>?_
  rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _),smul_eq_mul,←mul_assoc,←pow_add]
  congr 2;omega

/-- Actual polar disintegration of Lebesgue volume for any homogeneous observable. -/
theorem polar_split {n:ℕ} (F:T→ℂ)
 (hf:∀ r:ℝ,0<r→∀ x:T,F (r • x)=(r:ℂ)^(2*n)*F x):
 (∫x:T,F x*raw x)=(∫s:S,F s.val ∂angular)*((n+2).factorial:ℂ)/2:=by
  let e:=homeomorphUnitSphereProd T
  have hp (p:S×Ioi (0:ℝ)):F (e.symm p).val*raw (e.symm p).val=
    F p.1.val*((p.2.val^(2*n)*Real.exp (-(p.2.val^2)):ℝ):ℂ):=by
    change F ((homeomorphUnitSphereProd T).symm p).val*raw ((homeomorphUnitSphereProd T).symm p).val=_
    rw [homeomorphUnitSphereProd_symm_apply_coe,hf _ p.2.property,raw,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg p.2.property.le,mem_sphere_zero_iff_norm.mp p.1.property,mul_one]
    push_cast;ring
  calc
    _=∫x:({0}ᶜ:Set T),F x.val*raw x.val ∂volume.comap Subtype.val:=by
      rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x=>F x*raw x),restrict_compl_singleton]
    _=∫p,F (e.symm p).val*raw (e.symm p).val ∂angular.prod (Measure.volumeIoiPow 5):=by
      have h:=(volume:Measure T).measurePreserving_homeomorphUnitSphereProd.integral_comp
        e.measurableEmbedding (fun p=>F (e.symm p).val*raw (e.symm p).val)
      simpa only [e,Homeomorph.symm_apply_apply,dimension,show 6-1=5 from rfl,angular] using h
    _=_:=by
      simp_rw [hp]
      rw [integral_prod_mul (fun s:S=>F s.val) (fun r:Ioi (0:ℝ)=>((r.val^(2*n)*Real.exp (-(r.val^2)):ℝ):ℂ)),
          integral_complex_ofReal,radial_weight]
      push_cast;ring
theorem flat_homogeneous (a b:Ex) (r:ℝ) (x:T):
 flatPair a b (r • x)=(r:ℂ)^(deg a+deg b)*flatPair a b x:=by
  simp [flatPair,Gaussian.wave,PiLp.smul_apply,Complex.real_smul,mul_pow,
   Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,map_mul,map_pow,deg,pow_add] <;> ring
theorem coordinate_pair {n:ℕ} (a b:Ex) (h:deg a+deg b=2*n):
 mean (fun s=>flatPair a b s.val)=(2:ℂ)/(n+2).factorial*
   (if a=b then (Gaussian.multiplicity a:ℂ) else 0):=by
 have R:=polar_split (n:=n) (flatPair a b) (fun r _ x=>h ▸ flat_homogeneous a b r x)
 rw [flat_integral] at R
 unfold mean
 have hr:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 have hn:((n+2).factorial:ℂ)≠0:=by positivity
 field_simp [hr,hn] at R ⊢
 linear_combination -R
end AdS5CFT4.Protected.RoundFive
#print axioms AdS5CFT4.Protected.RoundFive.polar_split
#print axioms AdS5CFT4.Protected.RoundFive.coordinate_pair
