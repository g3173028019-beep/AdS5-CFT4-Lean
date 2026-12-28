import AdS5CFT4.SUSY.CalorimeterSmearing

/-! # A two-sided endpoint extension of the physical one-loop calorimeter
Subtract the test function's affine interpolant at the two physical
endpoints, not its value at just one. Lipschitz control proves absolute
convergence. Among extensions differing only by δ₀,δ₁ the energy and
rest-momentum Ward constraints at a positive perturbative order make it
unique. This is not a classification of arbitrary derivative contacts.
The measurable test Legendre P₂(cos χ) has a genuine order-a moment. -/
open Real Set MeasureTheory Filter
noncomputable section
namespace AdS5CFT4.SUSY.Calorimeter
def plus (f:ℝ→ℝ):=∫z,W z*remn f z ∂μ
def withContacts (a b:ℝ)(f:ℝ→ℝ):=plus f+a*f 0+b*f 1
def quadrupole(z:ℝ):=(3*(1-2*z)^2-1)/2

theorem Wpos {z:ℝ}(p:0<z)(h:z<1):0<W z:=by
  unfold W;exact div_pos (neg_pos.mpr (log_neg (sub_pos.mpr h) (by linarith))) (by positivity [sub_pos.mpr h])
theorem weighted_int:Integrable (fun z↦W z*smoothWeight z) μ:=Integrable.of_integral_ne_zero (by rw [smear_weak];positivity [Real.pi_pos])

theorem plus_int (f:ℝ→ℝ)(mf:Measurable f)(K:ℝ)
    (H:∀x∈Icc (0:ℝ) 1,∀y∈Icc (0:ℝ) 1,|f x-f y|≤K*|x-y|):
    Integrable (fun z↦W z*remn f z) μ:=by
  have M:Measurable (fun z↦W z*remn f z):=by unfold W remn;fun_prop
  apply (weighted_int.const_mul (2*K)).mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with z u
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Wpos u.1 u.2)]
  have T:=mul_le_mul_of_nonneg_left (remainder u.1.le u.2.le f K H) (Wpos u.1 u.2).le
  linarith only [T]

theorem on_interior {f:ℝ→ℝ}(l:f 0=0)(r:f 1=0):plus f=∫z,W z*f z ∂μ:=by simp [plus,remn,l,r]
theorem kills_affine (a b:ℝ):plus (fun z↦a+b*z)=0:=by
  have E(z:ℝ):remn (fun t↦a+b*t) z=0:=by unfold remn;ring
  simp [plus,E]
theorem ward_unique (a b:ℝ):
    (withContacts a b (fun _↦1)=0 ∧ withContacts a b id=0) ↔ a=0 ∧ b=0:=by
  have O:plus (fun _↦1)=0:=by simpa using kills_affine 1 0
  have X:plus id=0:=by change plus (fun z:ℝ↦z)=0;simpa using kills_affine 0 1
  unfold withContacts;simp [O,X];rintro rfl;simp

theorem quadrupole_shift:plus quadrupole= -π^2/4:=by
  have E(z:ℝ):W z*remn quadrupole z= -6*(W z*smoothWeight z):=by unfold quadrupole remn smoothWeight;ring
  unfold plus;simp_rw [E];rw [integral_const_mul,smear_weak];ring

#print axioms plus_int
#print axioms ward_unique
#print axioms quadrupole_shift
end AdS5CFT4.SUSY.Calorimeter
