import AdS5CFT4.Protected.BFSixConvolution
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian
/-! # Six-dimensional Newton star–triangle with its true inversion Jacobian
Dimension-lift of the checked 4/3 StarTriangle argument: exponents are now
four on the propagators, two on the output edges and twelve on the Jacobian. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BFExchange
open EuclideanGeometry MeasureTheory Set Real Filter
open scoped Topology
abbrev inv (a : E6) := inversion a 1
def triple (a b c x : E6) := 1/(dist x a^4*dist x b^4*dist x c^4)
def edges (a b c : E6) := dist a b^2*dist b c^2*dist c a^2

theorem jac (a x : E6) :
    |(fderiv ℝ (inv a) x).det|=1/(dist x a)^12 := by
  rw [inv,fderiv_inversion]
  let U:Submodule ℝ E6:=(ℝ ∙ (x-a))ᗮ
  change |LinearMap.det (((1:ℝ)/dist x a)^2 • U.reflection.toLinearMap)|=_
  simp only [LinearMap.det_smul,U.det_reflection,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,
    abs_of_nonneg (by positivity : 0≤1/dist x a),show Module.finrank ℝ E6=6 by simp [E6,E]];ring

theorem puncture (a : E6) : inv a '' ({a}ᶜ)=({a}ᶜ) := by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;exact fun hh=>hy ((inversion_eq_center one_ne_zero).mp hh)
  · intro hx;exact ⟨inv a x,fun hh=>hx ((inversion_eq_center one_ne_zero).mp hh),
      inversion_involution a x⟩
where inversion_involution (a x : E6) : inv a (inv a x)=x:= inversion_involutive a one_ne_zero x

theorem pull (a : E6) (f : E6→ℝ) :
    (∫ x,f x)=∫ x,(1/dist x a^12)*f (inv a x) := by
  have he:=integral_image_eq_integral_abs_det_fderiv_smul volume
    (s:=({a}ᶜ)) (f:=inv a) (f':=fun x=>fderiv ℝ (inv a) x) (measurableSet_singleton a).compl
    (fun x hx=>(hasFDerivAt_inversion (c:=a) (R:=1) (x:=x) hx).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (inversion_injective a one_ne_zero).injOn f
  simpa only [puncture,restrict_compl_singleton,jac,smul_eq_mul] using he

theorem distance_pull {a x b : E6} (hx : x≠a) (hb : b≠a) :
    dist (inv a x) b=dist b a/dist x a * dist x (inv a b) := by
  have hb' : inv a b≠a := fun h=>hb ((inversion_eq_center one_ne_zero).mp h)
  have hh:=dist_inversion_inversion hx hb' (1:ℝ)
  change dist (inv a x) (inv a (inv a b))=1^2/(dist x a*dist (inv a b) a)*dist x (inv a b) at hh
  rw [show inv a (inv a b)=b from inversion_involutive a one_ne_zero b,
    show dist (inv a b) a=1^2/dist b a from dist_inversion_center _ _ _,one_pow] at hh
  rw [hh];field_simp [(dist_pos.mpr hx).ne',(dist_pos.mpr hb).ne']

/-- Exact, finite star-triangle coefficient with all insertion distances. -/
theorem star_triangle {a b c : E6} (hab : a≠b) (hbc : b≠c) (hca : c≠a) :
    (∫ x,triple a b c x)=π^3/edges a b c := by
  have hb:=hab.symm
  have hbc' : inv a b≠inv a c:=fun h=>hbc (inversion_injective a one_ne_zero h)
  have hden (x:E6) (hx:x≠a) (hy:x≠inv a b) (hz:x≠inv a c) :
      (1/dist x a^12)*triple a b c (inv a x)=
      (1/(dist b a^4 * dist c a^4))*(1/(dist x (inv a b)^4*dist x (inv a c)^4)) := by
    unfold triple;rw [dist_inversion_center,one_pow,distance_pull hx hb,distance_pull hx hca]
    field_simp [(dist_pos.mpr hx).ne',(dist_pos.mpr hb).ne',(dist_pos.mpr hca).ne',
      (dist_pos.mpr hy).ne',(dist_pos.mpr hz).ne'] <;> ring
  rw [pull a (triple a b c)]
  calc
    _=∫ x:E6,(1/(dist b a^4*dist c a^4))*(1/(dist x (inv a b)^4*dist x (inv a c)^4)) :=
      integral_congr_ae <| by filter_upwards [volume.ae_ne a,volume.ae_ne (inv a b),volume.ae_ne (inv a c)] with x h0 h1 h2;exact hden x h0 h1 h2
    _=_ := by
      rw [integral_const_mul,show (∫ x,1/(dist x (inv a b)^4*dist x (inv a c)^4))=_ from convolution hbc',dist_inversion_inversion hb hca,one_pow,edges,dist_comm a b]
      field_simp [(dist_pos.mpr hb).ne',(dist_pos.mpr hca).ne',(dist_pos.mpr hbc).ne'] <;> ring

theorem star_integrable {a b c : E6} (hab : a≠b) (hbc : b≠c) (hca : c≠a) :
    Integrable (triple a b c) := by
  by_contra h
  have hh:=star_triangle hab hbc hca;rw [integral_undef h] at hh
  have hpos : 0<π^3/edges a b c := div_pos (pow_pos pi_pos _) (mul_pos (mul_pos (sq_pos_of_pos (dist_pos.mpr hab)) (sq_pos_of_pos (dist_pos.mpr hbc))) (sq_pos_of_pos (dist_pos.mpr hca)))
  linarith



end AdS5CFT4.Protected.Witten.BFExchange
#print axioms AdS5CFT4.Protected.Witten.BFExchange.star_triangle
