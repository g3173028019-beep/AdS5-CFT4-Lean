import AdS5CFT4.SUSY.MarginalDescendantGram
import AdS5CFT4.SUSY.MarginalSphereMatrix
/-! Actual normalized transition from a scalar primary to the
scalar P² tower of another long primary, by the separated
inverted three-point source and induced S³ unit-cylinder
measure. All angular matrix factors of this scalar tower are
derived, not assigned a primary transition coefficient. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalDescendant
open Real MeasureTheory Metric Set
open AdS5CFT4.SUSY.MarginalSpectral
open AdS5CFT4.Protected.Witten
open scoped BigOperators

def rawDescSource(Δa Δb:ℝ)(n:ℕ)(x:Point):ℝ:=
   lapIter n (fun w:Point=>crossQuad w x^(-threeHalfA Δa Δb)) 0
theorem actual_rawDescSource(Δa Δb:ℝ)(n:ℕ)(x:Point)(hx:dotSq x=1):
 rawDescSource Δa Δb n x=4^n*rise (threeHalfA Δa Δb) n*rise (threeHalfA Δa Δb-1) n:=by
 unfold rawDescSource
 have H:dotSq x=dotSq x*1:=by ring
 change lapIter n (kernel 1 (dotSq x) x (threeHalfA Δa Δb)) 0=_
 rw [actual_lapIter_kernel H n 0 (by rw [actual_quad_at_zero];norm_num)]
 unfold lapCoeff kernel
 rw [actual_quad_at_zero,one_rpow,mul_one,hx,mul_one]
def sphereCoords(x:Sphere4):Point:=fun i=>(x:E4) i
lemma sphereCoords_dotSq(x:Sphere4):dotSq (sphereCoords x)=1:=by
 have H:=EuclideanSpace.norm_sq_eq (x:E4)
 rw [mem_sphere_zero_iff_norm.mp x.2] at H
 simpa [dotSq,sphereCoords,Real.norm_eq_abs,sq_abs] using H.symm
def rawDescIntegrated(Δa Δb:ℝ)(n:ℕ)(C:ℂ):ℂ:=
 ∫x:Sphere4,((rawDescSource Δa Δb n (sphereCoords x)/sqrt (descGram Δb n)):ℝ) • C ∂Ω4
def transitionCoeff(Δa Δb:ℝ)(n:ℕ):ℝ:=
 rise (threeHalfA Δa Δb) n*rise (threeHalfA Δa Δb-1) n/sqrt (descDen Δb n)

theorem actual_normalizedDescCoeff(Δa Δb:ℝ)(hΔb:1<Δb)(n:ℕ)(x:Point)(hx:dotSq x=1):
 rawDescSource Δa Δb n x/sqrt (descGram Δb n)=transitionCoeff Δa Δb n:=by
 rw [actual_rawDescSource Δa Δb n x hx,actual_descNorm hΔb n]
 unfold transitionCoeff
 field_simp [(sqrt_pos.mpr (descDen_pos hΔb n)).ne']
theorem actual_normalizedDescIntegrated(Δa Δb:ℝ)(hΔb:1<Δb)(n:ℕ)(C:ℂ):
 rawDescIntegrated Δa Δb n C=(2*π^2*transitionCoeff Δa Δb n:ℝ) • C:=by
 unfold rawDescIntegrated
 simp_rw [actual_normalizedDescCoeff Δa Δb hΔb n _ (sphereCoords_dotSq _)]
 rw [integral_const,marginal_area,smul_smul]
lemma actual_primary_transition(Δa Δb:ℝ)(hΔb:1<Δb)(C:ℂ):
 rawDescIntegrated Δa Δb 0 C=cylinderTransition C:=by
 rw [actual_normalizedDescIntegrated Δa Δb hΔb 0 C,actual_cylinder_read]
 simp [transitionCoeff,descDen,rise]

def spectralWeight(Δa Δb:ℝ)(n:ℕ):ℝ:=
 (rise (threeHalfA Δa Δb) n*rise (threeHalfA Δa Δb-1) n)^2/descDen Δb n
theorem actual_desc_weight(Δa Δb:ℝ)(hΔb:1<Δb)(n:ℕ)(C:ℂ):
 Complex.normSq (rawDescIntegrated Δa Δb n C)=
 4*π^4*Complex.normSq C*spectralWeight Δa Δb n:=by
 rw [actual_normalizedDescIntegrated Δa Δb hΔb n C]
 change Complex.normSq ((↑(2*π^2*transitionCoeff Δa Δb n:ℝ):ℂ)*C)=_
 rw [Complex.normSq_mul,Complex.normSq_ofReal]
 unfold transitionCoeff spectralWeight
 rw [←pow_two,mul_pow,div_pow,sq_sqrt (descDen_pos hΔb n).le]
 ring
#print axioms actual_rawDescSource
#print axioms actual_normalizedDescIntegrated
#print axioms actual_desc_weight
end AdS5CFT4.SUSY.MarginalDescendant
