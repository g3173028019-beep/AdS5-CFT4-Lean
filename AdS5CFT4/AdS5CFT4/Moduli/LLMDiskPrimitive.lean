import AdS5CFT4.Moduli.LLMCircularGeometry
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Radial primitive of the LLM disk scalar and angular one-form. All
identities also hold when the source annulus degenerates to radius 0. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real Set MeasureTheory
def shellZ(s r y:ℝ):ℝ:=2*s*y^2*A s r y/(disc s r y)^3
def shellV(s r y:ℝ):ℝ:=2*r^2*s*B s r y/(disc s r y)^3
theorem discriminant {y:ℝ}(hy:0<y)(s r:ℝ):
    0<disc s r y ∧ disc s r y^2=(B s r y)^2+4*y^2*s^2 :=by
  have f:0<(B s r y)^2+4*y^2*s^2:=by
    by_cases h:s=0
    · subst s;unfold B;norm_num;positivity
    · positivity [sq_pos_of_ne_zero h]
  exact ⟨Real.sqrt_pos.mpr f,Real.sq_sqrt f.le⟩
theorem disc_prime {y:ℝ}(hy:0<y)(s r:ℝ):
    HasDerivAt (fun z↦disc z r y) (2*s*(2*y^2-B s r y)/disc s r y) s :=by
  have bd:HasDerivAt (fun t↦B t r y) (0-(2*s^1)*1) s:=(hasDerivAt_const s (r^2+y^2)).sub ((hasDerivAt_id s).fun_pow 2)
  have d:=((bd.fun_pow 2).fun_add (((hasDerivAt_id s).fun_pow 2).const_mul (4*y^2)))
  have p:=discriminant hy s r
  have nz:(B s r y)^2+4*y^2*s^2≠0:=by rw [←p.2];exact pow_ne_zero _ p.1.ne'
  apply (d.sqrt nz).congr_deriv
  change _=2*s*(2*y^2-B s r y)/Real.sqrt _
  have t:0<Real.sqrt ((B s r y)^2+4*y^2*s^2):=p.1
  norm_num;field_simp;ring
theorem ring_primitives {y:ℝ}(hy:0<y)(s r:ℝ):
    HasDerivAt (fun t↦1/2-diskZ t r y) (shellZ s r y) s ∧
    HasDerivAt (fun t↦diskV t r y) (shellV s r y) s :=by
  have bd:HasDerivAt (fun t↦B t r y) (0-(2*s^1)*1) s:=(hasDerivAt_const s (r^2+y^2)).sub ((hasDerivAt_id s).fun_pow 2)
  have ad:HasDerivAt (fun t↦A t r y) (0+(2*s^1)*1) s:=(hasDerivAt_const s (r^2+y^2)).add ((hasDerivAt_id s).fun_pow 2)
  have d:=disc_prime hy s r
  have ⟨p,q⟩:=discriminant hy s r
  constructor
  · apply ((hasDerivAt_const s (1/2:ℝ)).sub (bd.div (d.const_mul 2) (by positivity))).congr_deriv
    unfold shellZ;norm_num;field_simp;ring_nf;rw [q];unfold B A;ring
  · apply (((ad.div d p.ne').sub_const 1).div_const 2).congr_deriv
    unfold shellV;norm_num;field_simp;ring_nf;rw [q];unfold B A;ring
theorem empty_disk {y:ℝ}(hy:0<y)(r:ℝ):diskZ 0 r y=1/2 ∧ diskV 0 r y=0:=by
  have p:0<r^2+y^2:=by positivity
  have t:disc 0 r y=r^2+y^2:=by simp [disc,B,Real.sqrt_sq p.le]
  simp only [diskZ,diskV,t,B,A,zero_pow (by decide:2≠0),sub_zero,add_zero]
  constructor <;>field_simp <;>ring
theorem radial_disk {y:ℝ}(hy:0<y)(R r:ℝ):
    (∫s in 0..R,shellZ s r y)=1/2-diskZ R r y ∧
    (∫s in 0..R,shellV s r y)=diskV R r y :=by
  have cc:Continuous (fun s↦disc s r y):=by unfold disc B;fun_prop
  have cp:∀s,disc s r y^3≠0:=fun s↦pow_ne_zero _ (discriminant hy s r).1.ne'
  have cz:Continuous (fun s↦shellZ s r y):=by unfold shellZ A;fun_prop (disch:=exact cp)
  have cv:Continuous (fun s↦shellV s r y):=by unfold shellV B;fun_prop (disch:=exact cp)
  obtain ⟨a,b⟩:=empty_disk hy r
  constructor
  · simpa only [a,sub_self,sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=0) (b:=R) (fun s _↦(ring_primitives hy s r).1) (cz.intervalIntegrable _ _)
  · simpa only [b,sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=0) (b:=R) (fun s _↦(ring_primitives hy s r).2) (cv.intervalIntegrable _ _)
#print axioms radial_disk
end AdS5CFT4.Moduli.LLM
