import AdS5CFT4.Moduli.CoulombTwoChargeSpectrum
import AdS5CFT4.SUSY.MassiveRestUnitary
/-! Actual finite-color Cartan scalar weighting of independent
electric and magnetic central vectors (charge formula input).
The matrix result is tied to the already verified unitary rest
superalgebra mass bound and minimal oscillator representation sizes. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCharge
open StaticForce SUSY.MassiveRest SUSY.Scalar Matrix Real Finset
open scoped Matrix BigOperators

def centralVector {N:ℕ}(x:Positions N)(q:Fin N→ℝ):RealSix:=fun I=>∑ a,q a*x a I

theorem central_electric_root {N:ℕ}(g:ℝ)(x:Positions N)(a b:Fin N):
    centralVector x (photonCharge g a b)=fun I=>g*displacement x a b I:=by
  funext I
  exact photon_charge_pair g a b (fun j=>x j I)

theorem central_center_shift {N:ℕ}(x:Positions N)(q:Fin N→ℝ)(v:RealSix)
    (neutral:∑a,q a=0):
    centralVector (fun a I=>x a I+v I) q=centralVector x q:=by
  funext I
  simp only [centralVector,mul_add,sum_add_distrib,←sum_mul,neutral,zero_mul,add_zero]

theorem single_magnitude_iff(d e:RealSix)(U:FourByFour)(hu:U∈Matrix.unitaryGroup (Fin 4) ℂ)
    (z:Two→ℝ)(form:transform U (charge d e)=skewForm z)
    (hn:∀i,0≤z i)(hs:z 1≤z 0):z 0=z 1 ↔ D d e=0:=by
  obtain ⟨A,B⟩:=normal_invariants d e U hu z form
  constructor
  · intro E
    rw [E] at A B
    have F:z 1^2=massSum d e:=by linarith
    rw [F,sub_self] at B
    nlinarith
  · intro H
    have E:=skew_magnitudes d e U hu z form hn hs
    rw [H,sqrt_zero,mul_zero,add_zero,sub_zero] at E
    exact E.1.trans E.2.symm

theorem split_bound_and_saturated_count(d e:RealSix)(U:FourByFour)
    (hu:U∈Matrix.unitaryGroup (Fin 4) ℂ)(z:Two→ℝ)
    (form:transform U (charge d e)=skewForm z)(hn:∀i,0≤z i)(hs:z 1≤z 0)
    {M:ℝ}(Mp:0<M)(bounds:∀i,z i≤M):
    sqrt (massSum d e+2*sqrt (D d e))≤M ∧
    (z 0=M→
      (D d e=0→Module.finrank ℂ (MassiveFock M z)=16) ∧
      (0<D d e→Module.finrank ℂ (MassiveFock M z)=64)):=by
  have E:=skew_magnitudes d e U hu z form hn hs
  refine ⟨E.1 ▸ bounds 0,?_⟩
  intro hM
  constructor
  · intro H
    have same: z 0=z 1:=(single_magnitude_iff d e U hu z form hn hs).mpr H
    apply half_multiplet Mp z
    intro i;fin_cases i <;> simp_all
  · intro H
    have ne:z 0≠z 1:=fun H0=>H.ne' ((single_magnitude_iff d e U hu z form hn hs).mp H0)
    have lt:z 1<z 0:=lt_of_le_of_ne hs (Ne.symm ne)
    apply quarter_multiplet Mp z 0 hn hM
    intro j h;fin_cases j
    · contradiction
    · exact lt.trans_le (bounds 0)

theorem actual_unitary_mass_bound {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
    (d e:RealSix)(U:FourByFour)(hu:U∈Matrix.unitaryGroup (Fin 4) ℂ)(z:Two→ℝ)
    (form:transform U (charge d e)=skewForm z)(hn:∀i,0≤z i)(hs:z 1≤z 0)
    {M:ℝ}(Mp:0<M)(R:RestData (A:=EOp V) M z)(adj:adjointInput R){v:V}(hv:v≠0):
    sqrt (massSum d e+2*sqrt (D d e))≤M:=
  (split_bound_and_saturated_count d e U hu z form hn hs Mp (mass_bound R adj hv)).1

#print axioms central_electric_root
#print axioms actual_unitary_mass_bound
#print axioms central_center_shift
#print axioms split_bound_and_saturated_count
end AdS5CFT4.Moduli.TwoCharge
