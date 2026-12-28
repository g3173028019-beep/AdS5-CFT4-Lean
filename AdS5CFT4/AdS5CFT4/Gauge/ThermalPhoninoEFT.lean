import AdS5CFT4.Gauge.ThermalGravitinoKubo
/-! Four-dimensional linear first-gradient supercurrent EFT.  The
constitutive law (local supersymmetry thermodynamic Ward velocity
P/ε, and D_{3/2} measured by the specified transverse Kubo
prescription) is the physical input. We check the actual gamma
trace, its genuinely spin-3/2 spatial-gradient projection, and the
two propagating Fourier polarizations from current conservation.
This is not the existence proof of the corresponding longitudinal
bulk quasinormal mode. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalPhonino
open Matrix Complex Finset AdS5CFT4.SUSY.SchurKK
open ThermalGravitino (V)
open RNDirac (Ix gamma)
open scoped BigOperators

def space(i:Fin 3):Ix:=⟨i.val+1,by omega⟩
def spatial(i:Fin 3):Mat:=gamma (space i)
def time:Mat:=gamma 4
def proj(i j:Fin 3):Mat:=
  (if i=j then 1 else 0)-(1/3:ℂ) • (spatial i*spatial j)
lemma space_square(i:Fin 3):spatial i*spatial i=(1:Mat):=by
  unfold spatial
  rw [RNDirac.gamma_square]
  fin_cases i <;>norm_num [space,RNDirac.eta]
theorem actual_gamma_traceless_projector(j:Fin 3):
    (∑i:Fin 3,spatial i*proj i j)=0:=by
  have E(i:Fin 3):spatial i*proj i j=
    (if i=j then spatial i else 0)-(1/3:ℂ) • spatial j:=by
    unfold proj
    rw [mul_sub,Matrix.mul_smul,←mul_assoc,space_square,one_mul]
    by_cases h:i=j <;>simp [h]
  simp_rw [E]
  rw [Finset.sum_sub_distrib]
  have S:(∑ i:Fin 3,if i=j then spatial i else 0)=spatial j:=by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b hb h;simp [h]
    · simp
  have Z:(∑ _i:Fin 3,(1/3:ℂ) • spatial j)=spatial j:=by
    simp only [Fin.sum_univ_three]
    module
  rw [S,Z,sub_self]
theorem actual_projector_diagonal(i:Fin 3):proj i i=(2/3:ℂ) • (1:Mat):=by
  unfold proj
  rw [if_pos rfl,space_square]
  module

/-- S^t=ρ and S^i=v γ^i γ^t ρ−D_{3/2} P^{ij} ∂_jρ. -/
def current(v D:ℂ)(ρ:V)(d:Fin 3→V)(i:Fin 3):V:=
    v • (spatial i*ᵥ(time*ᵥρ))-D • (∑j:Fin 3,proj i j*ᵥd j)
def gammaTrace(v D:ℂ)(ρ:V)(d:Fin 3→V):V:=
    -(time*ᵥρ)+(∑i:Fin 3,spatial i*ᵥcurrent v D ρ d i)
theorem actual_constitutive_trace(v D:ℂ)(ρ:V)(d:Fin 3→V):
  gammaTrace v D ρ d=(3*v-1) • (time*ᵥρ):=by
  have N:(∑i:Fin 3,∑j:Fin 3,spatial i*ᵥ(proj i j*ᵥd j))=0:=by
    rw [Finset.sum_comm]
    have E(j:Fin 3):(∑i:Fin 3,spatial i*ᵥ(proj i j*ᵥd j))=0:=by
      simp_rw [Matrix.mulVec_mulVec]
      rw [←Matrix.sum_mulVec,actual_gamma_traceless_projector,Matrix.zero_mulVec]
    simp_rw [E]
    simp
  have A(i:Fin 3):spatial i*ᵥcurrent v D ρ d i=
      v • (time*ᵥρ)-D • (∑j:Fin 3,spatial i*ᵥ(proj i j*ᵥd j)):=by
    unfold current
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,space_square,Matrix.one_mulVec,
      Matrix.mulVec_smul,Matrix.mulVec_sum]
  unfold gammaTrace
  simp_rw [A]
  rw [Finset.sum_sub_distrib]
  simp only [←smul_sum]
  rw [N,smul_zero,sub_zero]
  simp only [Fin.sum_univ_three]
  module
theorem physical_trace(D:ℂ)(ρ:V)(d:Fin 3→V):gammaTrace (1/3) D ρ d=0:=by
  rw [actual_constitutive_trace]
  norm_num

def fourierGradient(k:ℂ)(ρ:V):Fin 3→V:=fun j=>if j=0 then (Complex.I*k) • ρ else 0
def continuity(v D ω k:ℂ)(ρ:V):V:=
    (-Complex.I*ω) • ρ+(Complex.I*k) • current v D ρ (fourierGradient k ρ) 0
def helicityOp:Mat:=spatial 0*time
theorem actual_continuity(v D ω k:ℂ)(ρ:V):
    continuity v D ω k ρ=
      ((-Complex.I*ω)+(2/3)*D*k^2) • ρ+(Complex.I*k*v) • (helicityOp*ᵥρ):=by
  unfold continuity current fourierGradient helicityOp
  simp only [Fin.sum_univ_three,Fin.isValue,if_pos rfl,show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,
    if_false,ite_true,Matrix.mulVec_zero,add_zero,actual_projector_diagonal,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.mulVec_mulVec,smul_sub,smul_smul,Complex.I_mul_I]
  have A:Complex.I*k*(D*(2/3*(Complex.I*k)))= -(2/3*D*k^2):=by
    linear_combination (k^2*D*(2/3)) * Complex.I_mul_I
  -- distribute the genuine projected derivative and combine the Fourier phases
  rw [A]
  module

theorem helicity_square:helicityOp*helicityOp=(1:Mat):=by
  unfold helicityOp spatial time
  have H:space 0≠4:=by decide
  have T:gamma 4*gamma 4= -(1:Mat):=by rw [RNDirac.gamma_square];norm_num [RNDirac.eta]
  have B:gamma 4*gamma (space 0)*gamma 4=gamma (space 0):=by
    rw [RNDirac.gamma_anti H.symm,neg_mul,mul_assoc,T,mul_neg,mul_one,neg_neg]
  rw [mul_assoc (gamma (space 0)),←mul_assoc (gamma 4),B,RNDirac.gamma_square]
  norm_num [space,RNDirac.eta]
/-- Two explicit nonzero spinor representatives, using the actual
four-component matrices inherited from the physical frame. -/
def helicity(s:ℂ):V:=fun i=>match i with
  | Sum.inl j=>if j=0 then 1 else -s
  | Sum.inr _=>0
theorem helicity_nonzero(s:ℂ):helicity s≠0:=by
  intro h
  have H:=congrFun h (Sum.inl 0)
  norm_num [helicity] at H
theorem actual_helicity(s:ℂ)(hs:s^2=1):helicityOp*ᵥhelicity s=s • helicity s:=by
  funext i
  rcases i with i|i <;>fin_cases i <;>
    norm_num [helicityOp,helicity,spatial,space,time,RNDirac.gamma,RNDirac.gammaScale,Γ,off,fourth,
      sig,AdS5CFT4.SUSY.pauli,Matrix.mulVec_mulVec,Matrix.mulVec,Matrix.mul_apply,
      Matrix.fromBlocks,Matrix.one_apply,dotProduct,Fin.sum_univ_two,Fintype.sum_sum_type,Complex.I_mul_I]
  all_goals simpa [pow_two] using hs.symm

theorem continuity_eigen_value {s:ℂ}(hs:s^2=1)(v D ω k:ℂ):
    continuity v D ω k (helicity s)=0 ↔
      ω=s*v*k-Complex.I*(2/3)*D*k^2:=by
  rw [actual_continuity,actual_helicity s hs,smul_smul,←add_smul]
  constructor
  · intro h
    have H:=congrFun h (Sum.inl 0)
    change ((-Complex.I*ω)+(2/3)*D*k^2+Complex.I*k*v*s)*1=0 at H
    rw [mul_one] at H
    calc
      ω=(Complex.I*((-Complex.I*ω)+(2/3)*D*k^2+Complex.I*k*v*s))+
          (s*v*k-Complex.I*(2/3)*D*k^2):=by linear_combination (ω-k*v*s)*Complex.I_mul_I
      _=_:=by rw [H,mul_zero,zero_add]
  · intro h
    rw [h]
    have E:(-Complex.I*(s*v*k-Complex.I*(2/3)*D*k^2))+(2/3)*D*k^2+Complex.I*k*v*s=0:=by
      linear_combination ((2/3)*D*k^2)*Complex.I_mul_I
    rw [E,zero_smul]

#print axioms actual_gamma_traceless_projector
#print axioms physical_trace
#print axioms actual_continuity
#print axioms helicity_square
#print axioms continuity_eigen_value
end AdS5CFT4.Gauge.ThermalPhonino
