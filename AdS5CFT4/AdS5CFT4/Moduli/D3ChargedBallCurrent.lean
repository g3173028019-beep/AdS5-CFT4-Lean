import AdS5CFT4.Moduli.D3ChargedBallResponse
import AdS5CFT4.Protected.KKVectorSourceUnit
/-! Independent canonical R-current normalization. The equal
Cartan generator uses 1/√3 in each orthogonal complex plane.
Its actual round mean squared length is 1/3, the same as a
unit single-plane Killing vector; the previously verified mixed
metric+RR light kinetic term supplies the same absolute coupling.
The same-energy relative entropy difference cancels the actual
vacuum ball modular energy. Classical large-N only. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedBall
open AdS5CFT4.Protected
open RoundFive KK.RVector
open Complex Real Finset MeasureTheory Filter Set
open scoped ComplexConjugate BigOperators Topology

def equalLength(s:S):ℂ:=(1/3)*(∑i:Fin 3,conj (s.val i)*s.val i)
theorem diagonal_true_length(s:S):equalLength s=1/3:=by
  have h:∑i:Fin 3,‖s.val i‖^2=(1:ℝ):=by
    rw [←PiLp.norm_sq_eq_of_L2,mem_sphere_zero_iff_norm.mp s.property,one_pow]
  unfold equalLength
  have H:(∑i:Fin 3,conj (s.val i)*s.val i)=1:=by
    simp_rw [mul_comm (conj _) _,Complex.mul_conj']
    exact_mod_cast h
  rw [H,mul_one]
theorem mean_one:RoundFive.mean (fun _:S=>(1:ℂ))=1:=by
  have h:=coordinate_pair (n:=0) (0:Ex) 0 (by simp [deg])
  have e:(fun s:S=>flatPair 0 0 s.val)=(fun _=>1):=by
    funext s;simp [flatPair,Gaussian.wave]
  rw [e] at h
  simpa [Gaussian.multiplicity] using h
theorem mean_scalar(c:ℂ):RoundFive.mean (fun _:S=>c)=c:=by
  have h:=mean_one
  unfold RoundFive.mean at h ⊢
  calc
    _= (Real.pi:ℂ)⁻¹^3*(∫_:S,(1:ℂ) ∂angular)*c:=by
      rw [mul_assoc,←integral_mul_const];simp
    _=_:=by rw [h,one_mul]
def diagReduced(K F:ℝ):ℝ:=K*(RoundFive.mean (fun s=>equalLength s*((kinetic 8 F (-F/8):ℝ):ℂ))).re
theorem independently_diag_kinetic(K F:ℝ):diagReduced K F=K*F^2/4:=by
  unfold diagReduced
  simp_rw [diagonal_true_length]
  rw [mean_scalar,kinetic_on_branch]
  norm_num [←Complex.ofReal_pow,Complex.mul_re] <;>ring
def diagCJ(L G:ℝ):ℝ:=(6/Real.pi^2)*(4*diagReduced (newton L G) 1)
theorem actual_diag_CJ(L G:ℝ):diagCJ L G=(6/Real.pi^2)*inverseCoupling L G:=by
  rw [diagCJ,independently_diag_kinetic,inverseCoupling,measured_kinetic]
theorem diagCJ_value {L G:ℝ}(Gp:0<G):diagCJ L G=3*L^3/(8*Real.pi^3*G):=by
  rw [diagCJ,independently_diag_kinetic]
  unfold newton
  field_simp [Gp.ne',Real.pi_ne_zero]
  <;>ring
theorem universal_coefficient {L G:ℝ}(lp:0<L)(Gp:0<G)(a:ℝ):
    Real.pi*a^2/(105*G*L^7)=8/35*(Charge.rhoR L G a)^2/diagCJ L G:=by
  rw [diagCJ_value Gp]
  unfold Charge.rhoR
  field_simp [lp.ne',Gp.ne',Real.pi_ne_zero]
  <;>ring

def equalEnergyRelativeDiff(L G m a R ε:ℝ):ℝ:=
    (HeatBall.modularEnergy R (3*m/(16*Real.pi*G*L^3))-physicalS L G m a R ε)-
    (HeatBall.modularEnergy R (3*m/(16*Real.pi*G*L^3))-physicalS L G m 0 R ε)
theorem exact_energy_cancellation(L G m a R ε:ℝ):
    equalEnergyRelativeDiff L G m a R ε= -(physicalS L G m a R ε-physicalS L G m 0 R ε):=by
  unfold equalEnergyRelativeDiff;ring
theorem actual_relative_charge_coefficient {L G:ℝ}(lp:0<L)(Gp:0<G)(m a:ℝ)(mp:0≤m):
    Tendsto (fun ε:ℝ=>limUnder (𝓝[>](0:ℝ))
      (fun R:ℝ=>equalEnergyRelativeDiff L G m a R ε/R^6))
      (𝓝[>]0) (𝓝 (8/35*(Charge.rhoR L G a)^2/diagCJ L G)):=by
  have e:(fun ε:ℝ=>limUnder (𝓝[>](0:ℝ))
      (fun R:ℝ=>equalEnergyRelativeDiff L G m a R ε/R^6))=ᶠ[𝓝[>]0]
      (fun ε=> -(limUnder (𝓝[>](0:ℝ))
      (fun R:ℝ=>(physicalS L G m a R ε-physicalS L G m 0 R ε)/R^6))):=by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with ε ep e1
    have h:=regulated_charge_slope lp G m a mp ep e1
    rw [h.limUnder_eq]
    have e: (fun R:ℝ=>equalEnergyRelativeDiff L G m a R ε/R^6)=
      fun R=> -((physicalS L G m a R ε-physicalS L G m 0 R ε)/R^6):=by
      funext R;rw [exact_energy_cancellation,neg_div]
    rw [e]
    exact h.neg.limUnder_eq
  apply Filter.Tendsto.congr' e.symm
  convert (actual_same_energy_entropy_coefficient lp G m a mp).neg using 2
  rw [←universal_coefficient lp Gp a]
  ring
#print axioms independently_diag_kinetic
#print axioms universal_coefficient
#print axioms actual_relative_charge_coefficient
end AdS5CFT4.Moduli.ChargedBall
