import AdS5CFT4.Protected.BulkSourceNormalization
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The actual separated-point renormalized scalar flux in AdS₅
Use the source-normalized bulk kernel at distinct x,y. Antisymmetrizing
the z⁻³ canonical radial flux with the non-normalizable mode z^(4−Δ)
cancels the source exponent and gives (2Δ−4)CΔ/|x−y|^(2Δ). Scalar kinetic
prefactor is one; delta-function/contact counterterms and the BF logarithm
are expressly outside this separated-point statement. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten
open Real Filter
open scoped Topology

/-- An independent kinetic/source normalization, also meaningful at the BF point. -/
def genK (C d z q : ℝ) := C * z^d * (q+z^2)^(-d)
def K (d z q : ℝ) := genK (kernelMass 4 d)⁻¹ d z q

theorem actual_kernel {d z : ℝ} (hz : 0<z) (x y : E4) :
    K d z (dist x y^2)=scalarBulkKernel d z x y / kernelMass 4 d := by
  rw [K,genK,scalarBulkKernel,Real.div_rpow hz.le (by positivity),Real.rpow_neg (by positivity)];ring

theorem gen_height (C : ℝ) {d z q : ℝ} (hz : 0<z) (hQ : 0<q+z^2) :
    HasDerivAt (fun t=>genK C d t q)
      (genK C d z q * (d/z-2*d*z/(q+z^2))) z := by
  have a := Real.hasDerivAt_rpow_const (p:=d) (Or.inl hz.ne')
  have b := (((hasDerivAt_pow 2 z).const_add q).rpow_const (p:=-d)
    (Or.inl hQ.ne'))
  have H := ((a.const_mul C).mul b)
  change HasDerivAt (fun t : ℝ => C*t^d*(q+t^2)^(-d)) _ z at H
  unfold genK
  convert H using 1 <;> try rfl
  rw [Real.rpow_sub_one hz.ne' d,Real.rpow_sub_one hQ.ne' (-d)]
  simp
  ring
theorem height_dK {d z q : ℝ} (hz : 0<z) (hQ : 0<q+z^2) :
    HasDerivAt (fun t=>K d t q) (K d z q * (d/z-2*d*z/(q+z^2))) z :=
  gen_height _ hz hQ

def flux (d z q : ℝ) :=
  (z^3)⁻¹*(z^(4-d)*deriv (fun t=>K d t q) z - deriv (fun t : ℝ=>t^(4-d)) z*K d z q)

theorem flux_at {d z q : ℝ} (hz : 0<z) (hq : 0<q+z^2) :
    flux d z q = (kernelMass 4 d)⁻¹*(q+z^2)^(-d)*(2*d-4-2*d*z^2/(q+z^2)) := by
  rw [flux,(height_dK hz hq).deriv,(Real.hasDerivAt_rpow_const (p:=4-d) (Or.inl hz.ne')).deriv,
     Real.rpow_sub_one hz.ne' (4-d), K,genK]
  have h : z^(4-d)*z^d=z^4 := by rw [←Real.rpow_add hz];norm_num
  set a := z^(4-d)
  set b := z^d
  have hb : b≠0 := (Real.rpow_pos_of_pos hz d).ne'
  rw [(eq_div_iff hb).mpr h]
  field_simp [hz.ne',hq.ne',hb] <;> ring

theorem separated_two_point {d : ℝ} (hd : 2<d) {x y : E4} (hxy : x≠y) :
    Tendsto (fun z => flux d z (dist x y^2)) (𝓝[>] (0:ℝ))
      (𝓝 ((2*d-4)*((d-1)*(d-2)/π^2)/(dist x y)^(2*d))) := by
  let q := dist x y ^2
  have hq : 0<q := sq_pos_of_pos (dist_pos.mpr hxy)
  have H : ContinuousAt (fun z:ℝ => (kernelMass 4 d)⁻¹*(q+z^2)^(-d)*
        (2*d-4-2*d*z^2/(q+z^2))) 0 := by
    fun_prop (disch:=first | positivity | norm_num [hq.ne'])
  have e : (kernelMass 4 d)⁻¹*q^(-d)*(2*d-4) =
    (2*d-4)*((d-1)*(d-2)/π^2)/(dist x y)^(2*d) := by
    rw [source_prefactor hd,Real.rpow_neg hq.le]
    have eq : q^d=(dist x y)^(2*d) := by rw [Real.rpow_mul dist_nonneg];simp [q]
    rw [eq];ring
  rw [←e]
  apply (show Tendsto (fun z:ℝ => (kernelMass 4 d)⁻¹*(q+z^2)^(-d)*
      (2*d-4-2*d*z^2/(q+z^2))) (𝓝[>] 0) (𝓝 _) by
    simpa using H.continuousWithinAt.tendsto (s:=Set.Ioi 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz using (flux_at (show 0<z from hz) (by positivity : 0<q+z^2)).symm

end AdS5CFT4.Protected.Witten
#print axioms AdS5CFT4.Protected.Witten.actual_kernel
#print axioms AdS5CFT4.Protected.Witten.separated_two_point
