import AdS5CFT4.SUSY.SpinningStressAngular
import AdS5CFT4.SUSY.SpinningMarginalPhysicalSource
/-! Physical dilation charge Ward for the parity-even tensor structures of
arbitrary integer-spin STF external primaries. The middle leg is the original
conserved stress tensor, normalized by D=-∫T_nn on the unit radial cylinder.
Its local conservation/contact normalization is a physical Ward input, not
inferred from the trace completion. The resulting constraint is on the true
separated three-point OPE coefficients, without assuming a single structure. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpinningMarginal
open BigOperators Complex MeasureTheory

structure StressMonomial where
  pattern:StressPattern
  cross:ℕ
  left:ℕ
  right:ℕ

def StressMonomial.read(t:StressMonomial)(s:S)(z w u:Four):ℂ:=
  stressTerm t.pattern t.cross t.left t.right s z w u
abbrev StressMonomial.radial(t:StressMonomial)(z w:Four)(s:S):ℂ:=
  stressRadialTerm t.pattern t.cross t.left t.right z w s
abbrev StressMonomial.leftSpin(t:StressMonomial):ℕ:=SpinningMarginal.leftSpin t.pattern t.cross t.left
abbrev StressMonomial.rightSpin(t:StressMonomial):ℕ:=SpinningMarginal.rightSpin t.pattern t.cross t.right
abbrev StressMonomial.coefficient(t:StressMonomial):ℂ:=stressCoefficient t.pattern t.left

def stressPacket{A:Type*}[Fintype A](ts:A→StressMonomial)(c:A→ℂ)(s:S)(z w u:Four):ℂ:=
  ∑a,c a*(ts a).read s z w u

def stressCharge{A:Type*}[Fintype A](ts:A→StressMonomial)(c:A→ℂ)(z w:Four):ℂ:=
  -(∫s:S,radialRead s (fun u=>stressPacket ts c s z w u) ∂angular)

lemma actual_packet_trace{A:Type*}[Fintype A](ts:A→StressMonomial)(c:A→ℂ)(s:S)(z w:Four):
    radialRead s (fun u=>stressPacket ts c s z w u)=∑a,c a*(ts a).radial z w s:=by
  simp only [radialRead,stressPacket,StressMonomial.read,StressMonomial.radial,stressRadialTerm]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ),Finset.sum_div,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [←Finset.mul_sum]
  ring

theorem actual_same_spin_charge{A:Type*}[Fintype A](ts:A→StressMonomial)(c:A→ℂ)
    (l:ℕ)(L:∀a,(ts a).leftSpin=l)(R:∀a,(ts a).rightSpin=l)(z w:Four)
    (hz:dot z z=0)(hw:dot w w=0):
    stressCharge ts c z w= -(2*(Real.pi:ℂ)^2*(dot z w)^l)*∑a,c a*(ts a).coefficient:=by
  unfold stressCharge
  simp_rw [actual_packet_trace]
  rw [integral_finsetSum,Finset.mul_sum,←Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl
    intro a _
    have E:(ts a).leftSpin=(ts a).rightSpin:=(L a).trans (R a).symm
    rw [integral_const_mul,actual_same_spin _ _ _ _ _ _ hz hw E,show leftSpin (ts a).pattern (ts a).cross (ts a).left=l from L a]
    ring
  · intro a _
    exact (continuous_const.mul (actual_stress_radial_cont _ _ _ _ _ _ hz hw)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem actual_unequal_spin_charge{A:Type*}[Fintype A](ts:A→StressMonomial)(c:A→ℂ)
    (l m:ℕ)(N:l≠m)(L:∀a,(ts a).leftSpin=l)(R:∀a,(ts a).rightSpin=m)(z w:Four)
    (hz:dot z z=0)(hw:dot w w=0):stressCharge ts c z w=0:=by
  unfold stressCharge
  simp_rw [actual_packet_trace]
  rw [integral_finsetSum]
  · rw [Finset.sum_eq_zero,neg_zero]
    intro a _
    have E:(ts a).leftSpin≠(ts a).rightSpin:=by rw [L a,R a];exact N
    rw [integral_const_mul,actual_different_spin _ _ _ _ _ _ hz hw E,mul_zero]
  · intro a _
    exact (continuous_const.mul (actual_stress_radial_cont _ _ _ _ _ _ hz hw)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem normalized_charge_ward{A:Type*}[Fintype A](ts:A→StressMonomial)(c:A→ℂ)
    (l:ℕ)(L:∀a,(ts a).leftSpin=l)(R:∀a,(ts a).rightSpin=l)(delta:ℝ)
    (W:stressCharge ts c bra ket=delta):
    ∑a,c a*(ts a).coefficient= -(delta:ℂ)/(2*(Real.pi:ℂ)^2):=by
  rw [actual_same_spin_charge ts c l L R bra ket bra_null ket_null,unit_pair,one_pow,mul_one] at W
  have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  field_simp [P]
  linear_combination -W

def scalarStressTerm:StressMonomial:=⟨.vv,0,0,0⟩

theorem scalar_absolute_charge(delta:ℝ)(c:ℂ)
    (W:stressCharge (fun _:Unit=>scalarStressTerm) (fun _=>c) bra ket=delta):
    c= -(2*(delta:ℂ))/(3*(Real.pi:ℂ)^2):=by
  have E:=normalized_charge_ward (fun _:Unit=>scalarStressTerm) (fun _=>c) 0
    (fun _=>rfl) (fun _=>rfl) delta W
  norm_num [scalarStressTerm,StressMonomial.coefficient,stressCoefficient,leadingWeight,
    traceWeight,leftDegree,angularCoefficient] at E
  have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  field_simp [P] at E ⊢
  linear_combination E/2

#print axioms actual_packet_trace
#print axioms actual_same_spin_charge
#print axioms actual_unequal_spin_charge
#print axioms normalized_charge_ward
#print axioms scalar_absolute_charge
end AdS5CFT4.SUSY.SpinningMarginal
