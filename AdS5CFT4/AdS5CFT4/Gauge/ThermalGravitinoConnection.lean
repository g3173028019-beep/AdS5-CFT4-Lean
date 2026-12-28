import AdS5CFT4.Gauge.ThermalGravitinoClifford
/-! The actual vector-index part of the spin-3/2 covariant jet from
the measured black D3 Cartan connection. The Dirac spinor
connection alone is insufficient. Verify Clifford compatibility
of the complete vector-spinor trace and the exact vector part in
the physical frame. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalGravitino
open Matrix Complex Finset AdS5CFT4.SUSY.SchurKK
open RNDirac (Ix gamma)
open ThermalDilatino (omega coefficient spinConnection inverseViel)
open scoped BigOperators

def vectorConnection (L f D:ℝ)(μ b:Ix)(ψ:VectorSpin):V:=
  -∑c:Ix,((RNDirac.eta c*omega L f D μ c b:ℝ):ℂ) • ψ c
theorem vector_connection_exact(L f D:ℝ)(μ b:Ix)(ψ:VectorSpin):
    vectorConnection L f D μ b ψ=
      if μ=0 then 0 else if b=0 then
        -((RNDirac.eta μ*coefficient L f D μ:ℝ):ℂ) • ψ μ
      else if b=μ then (coefficient L f D μ:ℂ) • ψ 0 else 0:=by
  fin_cases μ <;>fin_cases b <;>
    norm_num [vectorConnection,omega,coefficient,RNDirac.eta,Fin.sum_univ_five,smul_add] <;>module

theorem spinConnection_simple(L f D:ℝ)(μ:Ix)(h:μ≠0):
    spinConnection L f D μ=((coefficient L f D μ:ℂ)/2) • (gamma μ*gamma 0):=by
  rw [ThermalDilatino.actual_spin_connection,if_neg h,
    RNDirac.gamma_anti (Ne.symm h)]
  module

lemma gamma_comm_pair(μ b:Ix)(hμ:μ≠0):
    gamma b*(gamma μ*gamma 0)-(gamma μ*gamma 0)*gamma b=
      if b=μ then (2*(RNDirac.eta μ:ℂ)) • gamma 0
      else if b=0 then (-2:ℂ) • gamma μ else 0:=by
  by_cases H:b=μ
  · subst b
    rw [if_pos rfl,mul_assoc (gamma μ) (gamma 0) (gamma μ),←mul_sub]
    exact ThermalDilatino.gamma_pair_contract hμ
  by_cases Q:b=0
  · subst b
    rw [if_neg (Ne.symm hμ),if_pos rfl,←mul_assoc,
      RNDirac.gamma_anti (Ne.symm hμ),neg_mul,mul_assoc,RNDirac.gamma_square,
      show RNDirac.eta 0=1 from rfl,Complex.ofReal_one,one_smul,mul_one]
    module
  rw [if_neg H,if_neg Q,←mul_assoc,RNDirac.gamma_anti H,neg_mul,mul_assoc,
    RNDirac.gamma_anti Q,mul_neg,neg_neg,mul_assoc,sub_self]

theorem spin_commutation(L f D:ℝ)(μ b:Ix):
    gamma b*spinConnection L f D μ-spinConnection L f D μ*gamma b=
      if μ=0 then 0 else if b=μ then ((RNDirac.eta μ*coefficient L f D μ:ℝ):ℂ) • gamma 0
      else if b=0 then -(coefficient L f D μ:ℂ) • gamma μ else 0:=by
  by_cases H:μ=0
  · subst μ;simp [ThermalDilatino.actual_spin_connection]
  rw [if_neg H,spinConnection_simple _ _ _ _ H,Matrix.mul_smul,smul_mul_assoc,←smul_sub,gamma_comm_pair _ _ H]
  split_ifs <;>push_cast <;>module

theorem covariant_connection_trace(L f D:ℝ)(μ:Ix)(ψ:VectorSpin):
    trace (fun b=>spinConnection L f D μ*ᵥψ b+vectorConnection L f D μ b ψ)=
      spinConnection L f D μ*ᵥtrace ψ:=by
  have S(b:Ix):gamma b*ᵥ(spinConnection L f D μ*ᵥψ b)=
      spinConnection L f D μ*ᵥ(gamma b*ᵥψ b)+
        (gamma b*spinConnection L f D μ-spinConnection L f D μ*gamma b)*ᵥψ b:=by
    simp only [Matrix.mulVec_mulVec,Matrix.sub_mulVec]
    abel
  unfold trace
  simp_rw [Matrix.mulVec_add,S,sum_add_distrib]
  rw [←Matrix.mulVec_sum]
  have E:(∑b:Ix,(gamma b*spinConnection L f D μ-spinConnection L f D μ*gamma b)*ᵥψ b)+
      (∑b:Ix,gamma b*ᵥvectorConnection L f D μ b ψ)=0:=by
    by_cases H:μ=0
    · subst μ;simp [spin_commutation,vector_connection_exact]
    have F(b:Ix):(gamma b*spinConnection L f D μ-spinConnection L f D μ*gamma b)*ᵥψ b=
        (if b=μ then ((RNDirac.eta μ*coefficient L f D μ:ℝ):ℂ) • (gamma 0*ᵥψ b) else 0)+
          (if b=0 then -(coefficient L f D μ:ℂ) • (gamma μ*ᵥψ b) else 0):=by
      rw [spin_commutation,if_neg H]
      by_cases B:b=μ
      · subst b;simp [H,Matrix.smul_mulVec]
      · simp [B,Matrix.smul_mulVec] <;> split_ifs <;>try simp [Matrix.smul_mulVec,Matrix.neg_mulVec]
    have G(b:Ix):gamma b*ᵥvectorConnection L f D μ b ψ=
        (if b=0 then -((RNDirac.eta μ*coefficient L f D μ:ℝ):ℂ) • (gamma 0*ᵥψ μ) else 0)+
          (if b=μ then (coefficient L f D μ:ℂ) • (gamma μ*ᵥψ 0) else 0):=by
      rw [vector_connection_exact,if_neg H]
      by_cases B:b=0
      · subst b;simp [Ne.symm H,Matrix.mulVec_smul,Matrix.mulVec_neg]
      · simp [B];split_ifs with Q
        · subst b;simp [Matrix.mulVec_smul]
        · simp
    simp_rw [F,G,sum_add_distrib]
    simp
    module
  rw [add_assoc,E,add_zero]

def coordinateJet(L f D:ℝ)(pjet:Jet)(ψ:VectorSpin)(μ b:Ix):V:=
    pjet μ b+spinConnection L f D μ*ᵥψ b+vectorConnection L f D μ b ψ
def physicalJet(L f r D:ℝ)(pjet:Jet)(ψ:VectorSpin)(a b:Ix):V:=
    (inverseViel L f r a a:ℂ) • coordinateJet L f D pjet ψ a b

theorem actual_trace_compatibility(L f r D:ℝ)(pjet:Jet)(ψ:VectorSpin)
    (hψ:trace ψ=0)(hpartial:∀μ,trace (pjet μ)=0)(a:Ix):
    trace (physicalJet L f r D pjet ψ a)=0:=by
  have E:coordinateJet L f D pjet ψ a=
      fun b=>pjet a b+(spinConnection L f D a*ᵥψ b+vectorConnection L f D a b ψ):=by
    funext b;unfold coordinateJet;abel
  unfold physicalJet trace
  simp_rw [Matrix.mulVec_smul,←smul_sum,E,Matrix.mulVec_add,sum_add_distrib]
  rw [show (∑b:Ix,gamma b*ᵥpjet a b)=trace (pjet a) from rfl,hpartial]
  have J:=covariant_connection_trace L f D a ψ
  rw [hψ,Matrix.mulVec_zero] at J
  unfold trace at J
  simp only [Matrix.mulVec_add,sum_add_distrib] at J
  rw [J,zero_add,smul_zero]

#print axioms vector_connection_exact
#print axioms spin_commutation
#print axioms actual_trace_compatibility
end AdS5CFT4.Gauge.ThermalGravitino
