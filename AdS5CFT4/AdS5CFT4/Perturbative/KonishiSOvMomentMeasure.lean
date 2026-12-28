import AdS5CFT4.Perturbative.KonishiSOvMomentEnvelope
import AdS5CFT4.Perturbative.MirrorDrivingBounds

/-! Actual real-axis moment integrals and the positive mirror-charge
tower in the SoV bottom determinant, for sufficiently high indices.
The only extra analytic input is the explicitly stated global
polynomial bound on shifted Q-bilinears. Low divergent moments may
instead require the original paper's analytic continuation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open MeasureTheory Real Complex
set_option backward.isDefEq.respectTransparency false

def momentTerm(Q T:ShiftedQ)(g:ℝ)(p m n a:ℕ):ℂ:=
  ∫u:ℝ,rawMomentKernel Q T g p m n a u
def lorentzMass:ℝ:=∫u:ℝ,1/(1+u^2)
def chargeMass:ℝ:=∑'a:ℕ,1/((a:ℝ)+1)^2
def rawMoment(Q T:ShiftedQ)(g:ℝ)(p m n:ℕ):ℂ:=
  Complex.I/((g*π:ℝ):ℂ) * ∑'a:ℕ,momentTerm Q T g p m n (a+1)

theorem charge_mass_summable:Summable (fun a:ℕ=>1/((a:ℝ)+1)^2):=by
  simpa only [Nat.cast_add,Nat.cast_one] using
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide:1<2))

theorem lorentz_mass_L1:Integrable (fun u:ℝ=>1/(1+u^2)):=by
  convert MagnonRep.Mirror.rational_moment_one (Q:=1) (by decide) using 1
  funext u
  simp [Konishi.moment,add_comm]

theorem moment_measurable(Q T:ShiftedQ)(HQ:∀a i,Measurable (Q a i))(HT:∀a i,Measurable (T a i))
    {g:ℝ}(G:0<g)(p m n:ℕ){a:ℕ}(A:0<a):
    Measurable (rawMomentKernel Q T g p m n a):=by
  have U:Measurable (shiftedPlus g a):=(shiftedPlus_cont G A).measurable
  have V:Measurable (shiftedMinus g a):=(shiftedMinus_cont G A).measurable
  unfold rawMomentKernel momentWeight qBilinear
  exact (((((U.inv.pow_const _).mul (V.inv.pow_const _)).mul
    ((U.sub U.inv).inv)).mul ((V.sub V.inv).inv))).mul
    ((((HQ a 3).mul (HT a 0)).add ((HQ a 1).mul (HT a 2))).sub
      ((HQ a 0).mul (HT a 3)) |>.sub ((HQ a 2).mul (HT a 1)))

theorem actual_moment_L1(Q T:ShiftedQ)(HQ:∀a i,Measurable (Q a i))(HT:∀a i,Measurable (T a i))
    {g C:ℝ}(G:0<g)(C0:0≤C)(d p m n:ℕ)(H:d+4≤m+n){a:ℕ}(A:0<a)
    (P:∀u:ℝ,‖qBilinear Q T a u‖≤C*(1+|u|+(a:ℝ))^d):
    Integrable (rawMomentKernel Q T g p m n a) ∧
    ‖momentTerm Q T g p m n a‖≤momentCap g C d*(invRho g)^(m+n)/(a:ℝ)^2*lorentzMass:=by
  let B:=momentCap g C d*(invRho g)^(m+n)/(a:ℝ)^2
  have X:Integrable (fun u:ℝ=>B*(1/(1+u^2))):=lorentz_mass_L1.const_mul B
  have Y:∀u:ℝ,‖rawMomentKernel Q T g p m n a u‖≤B*(1/(1+u^2)):=by
    intro u
    have T:=actual_raw_moment_envelope Q T G C0 d p m n H A u (P u)
    unfold B
    rw [div_mul_div_comm,mul_one]
    exact T
  have Z:=ae_of_all volume Y
  refine ⟨X.mono' (moment_measurable Q T HQ HT G p m n A).aestronglyMeasurable Z,?_⟩
  have J:=norm_integral_le_of_norm_le X Z
  simpa only [integral_const_mul,momentTerm,lorentzMass,B] using J

theorem lorentz_mass_nonneg:0≤lorentzMass:=integral_nonneg (by intro u;positivity)
theorem charge_mass_nonneg:0≤chargeMass:=tsum_nonneg (by intro a;positivity)

def physicalMomentCap(g C:ℝ)(d:ℕ):ℝ:=
  ‖Complex.I/((g*π:ℝ):ℂ)‖*momentCap g C d*lorentzMass*chargeMass

theorem actual_high_moment(Q T:ShiftedQ)(HQ:∀a i,Measurable (Q a i))(HT:∀a i,Measurable (T a i))
    {g C:ℝ}(G:0<g)(C0:0≤C)(d p m n:ℕ)(H:d+4≤m+n)
    (P:∀a:ℕ,0<a→∀u:ℝ,‖qBilinear Q T a u‖≤C*(1+|u|+(a:ℝ))^d):
    Summable (fun a:ℕ=>‖momentTerm Q T g p m n (a+1)‖) ∧
    ‖rawMoment Q T g p m n‖≤physicalMomentCap g C d*(invRho g)^(m+n):=by
  let B:=momentCap g C d*(invRho g)^(m+n)*lorentzMass
  have X:Summable (fun a:ℕ=>B*(1/((a:ℝ)+1)^2)):=charge_mass_summable.mul_left B
  have Y:∀a:ℕ,‖momentTerm Q T g p m n (a+1)‖≤B*(1/((a:ℝ)+1)^2):=by
    intro a
    have E:0<a+1:=by omega
    have U:=(actual_moment_L1 Q T HQ HT G C0 d p m n H E (P _ E)).2
    simpa only [Nat.cast_add,Nat.cast_one] using U.trans_eq (by unfold B;push_cast;ring)
  have S:=Summable.of_nonneg_of_le (fun a=>norm_nonneg _) Y X
  refine ⟨S,?_⟩
  unfold rawMoment physicalMomentCap
  rw [norm_mul]
  have R:‖∑'a:ℕ,momentTerm Q T g p m n (a+1)‖≤B*chargeMass:=
    (norm_tsum_le_tsum_norm S).trans ((S.tsum_le_tsum Y X).trans_eq (by rw [tsum_mul_left];rfl))
  exact (mul_le_mul_of_nonneg_left R (norm_nonneg _)).trans_eq (by unfold B;ring)

#print axioms actual_high_moment
end AdS5CFT4.Perturbative.KonishiSOv
