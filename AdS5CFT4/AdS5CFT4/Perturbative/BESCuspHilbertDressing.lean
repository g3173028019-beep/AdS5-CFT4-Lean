import AdS5CFT4.Perturbative.BESCuspHilbertOperator
import Mathlib.MeasureTheory.Integral.Prod
/-! # Actual doubled dressing is ordered composition on the thermal Hilbert space.
The non-symmetric kernel K₁*z*K₀ is not assumed to be positive or
self-adjoint. Prove its exact bounded-operator product using genuine
absolute integrability, with the original 8g² coefficient and correct
operator order. This is the key to the finite-g coercive factorization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
theorem dressing_product_L1(g t:ℝ)(f:H):
    Integrable (fun p:ℝ×ℝ=>K1 g t p.2*K0 g p.2 p.1*f p.1) (thermalMeasure.prod thermalMeasure):=by
  have C1:Continuous (fun p:ℝ×ℝ=>K1 g t p.2):=by
    change Continuous ((K1 g t) ∘ (Prod.snd:ℝ×ℝ→ℝ))
    exact (K1_right_cont g t).comp continuous_snd
  have C0:Continuous (fun p:ℝ×ℝ=>K0 g p.2 p.1):=by
    change Continuous ((fun q:ℝ×ℝ=>K0 g q.1 q.2) ∘ (fun p:ℝ×ℝ=>(p.2,p.1)))
    exact (continuous_K0 g).comp (continuous_snd.prodMk continuous_fst)
  have C:=C1.mul C0
  apply (((H_L1 f).norm.const_mul (1/4)).comp_fst thermalMeasure).mono'
    (C.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_fst)
  apply ae_of_all _
  intro p
  change ‖K1 g t p.2*K0 g p.2 p.1*f p.1‖≤1/4*‖f p.1‖
  rw [Real.norm_eq_abs,abs_mul,abs_mul,←Real.norm_eq_abs (f p.1)]
  have A:|K1 g t p.2| * |K0 g p.2 p.1|≤1/4:=
    (mul_le_mul (K1_bound _ _ _) (K0_bound _ _ _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  exact mul_le_mul_of_nonneg_right A (norm_nonneg _)
theorem composition_actual(g t:ℝ)(f:H):
    (∫s,(∫r,K1 g t r*K0 g r s ∂thermalMeasure)*f s ∂thermalMeasure)=
      Happly (oddKernel g) (HOp (evenKernel g) f) t:=by
  simp_rw [←integral_mul_const]
  rw [integral_integral_swap (f:=fun s r=>K1 g t r*K0 g r s*f s) (dressing_product_L1 g t f)]
  simp_rw [mul_assoc,integral_const_mul]
  unfold Happly
  apply integral_congr_ae
  filter_upwards [HOp_ae (evenKernel g) f] with r R
  change K1 g t r*(∫s,K0 g r s*f s ∂thermalMeasure)=K1 g t r*(HOp (evenKernel g) f) r
  rw [R]
  rfl
def dressingKernel(g:ℝ):Kernel:=⟨Kd g,2*g^2*moment 1,by positivity [(moment_pos 1 (by decide)).le],continuous_Kd g,Kd_bound g⟩
theorem Hd_apply(g t:ℝ)(f:H):Happly (dressingKernel g) f t=
    8*g^2*Happly (oddKernel g) (HOp (evenKernel g) f) t:=by
  change (∫s,Kd g t s*f s ∂thermalMeasure)=_
  have E:(fun s=>Kd g t s*f s)=(fun s=>8*g^2*((∫r,K1 g t r*K0 g r s ∂thermalMeasure)*f s)):=by
    funext s;rw [Kd,←thermal_measure_integral];ring
  rw [E,integral_const_mul,composition_actual]
theorem full_apply_actual(g t:ℝ)(f:H):Happly (fullKernel g) f t=
    Happly (evenKernel g) f t+Happly (oddKernel g) f t+
      8*g^2*Happly (oddKernel g) (HOp (evenKernel g) f) t:=by
  rw [←Hd_apply]
  unfold Happly
  change (∫s,(K0 g t s+K1 g t s+Kd g t s)*f s ∂thermalMeasure)=_
  simp_rw [add_mul]
  have A:Integrable (fun s=>K0 g t s*f s) thermalMeasure:=Happly_L1 (evenKernel g) f t
  have B:Integrable (fun s=>K1 g t s*f s) thermalMeasure:=Happly_L1 (oddKernel g) f t
  have C:Integrable (fun s=>Kd g t s*f s) thermalMeasure:=Happly_L1 (dressingKernel g) f t
  have E:=integral_add (A.add B) C
  have J:=integral_add A B
  change (∫s,K0 g t s*f s+K1 g t s*f s+Kd g t s*f s ∂thermalMeasure)=_ at E
  change (∫s,K0 g t s*f s+K1 g t s*f s ∂thermalMeasure)=_ at J
  simp only [Pi.add_apply] at E
  rw [E,J]
  rfl
theorem HOp_full(g:ℝ)(f:H):
    HOp (fullKernel g) f=HOp (evenKernel g) f+HOp (oddKernel g) f+
      (8*g^2) • HOp (oddKernel g) (HOp (evenKernel g) f):=by
  apply Lp.ext
  let a:= HOp (evenKernel g) f
  let b:= HOp (oddKernel g) f
  let c:= HOp (oddKernel g) (HOp (evenKernel g) f)
  filter_upwards [HOp_ae (fullKernel g) f,HOp_ae (evenKernel g) f,HOp_ae (oddKernel g) f,
    HOp_ae (oddKernel g) (HOp (evenKernel g) f),Lp.coeFn_add a b,Lp.coeFn_add (a+b) ((8*g^2) • c),
    Lp.coeFn_smul (8*g^2) c] with t F A B C S T U
  change (HOp (fullKernel g) f) t=(a+b+(8*g^2)•c) t
  rw [F,T]
  simp only [Pi.add_apply]
  rw [S,U]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change _=a t+b t+8*g^2*c t
  unfold a b c
  rw [A,B,C,full_apply_actual]
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.HOp_full
