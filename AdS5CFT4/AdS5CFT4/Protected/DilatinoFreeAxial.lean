import AdS5CFT4.Protected.FreeSupercurrentAxialWick

/-! Selected free spin-1/2 light-sector operator ½F_{ab}γ^{ab}λ
in the same canonical free vector multiplet convention. This is the
literal free gauge-field/gaugino component of a dimension-7/2
superdescendant, not the complete interacting N=4 multiplet. Unlike
the supercurrent there is no external vector gamma matrix to project. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5.FreeCurrent
open AdS5CFT4.SUSY.SchurKK AdS5CFT4.Gauge.FreeVector Matrix Finset
open scoped BigOperators
def spinHalfWick(κ t:ℝ):Mat:=∑p∈pairs,∑q∈pairs,
    -((FF κ t p.1 p.2 q.1 q.2:ℝ):ℂ) • (γ2 p.1 p.2*freeSpin κ (axis t)*γ2 q.1 q.2)
lemma pair_spin_half(p:D×D)(hp:p∈pairs)(r:D):
    -flipSign p r • (γ2 p.1 p.2*γ r*γ2 p.1 p.2)=γ r:=by
  rw [conjugate_pair p hp r,smul_mul_assoc,mul_assoc,pair_square p hp,mul_neg,mul_one,smul_neg,smul_neg,smul_smul,←neg_smul]
  have E: -(-flipSign p r*flipSign p r)=1:=by rw [neg_mul,neg_neg,←pow_two,flip_sq]
  rw [E,one_smul]
theorem actual_spin_half_axial(κ t:ℝ)(ht:t≠0):spinHalfWick κ t=((48*κ^2/t^7:ℝ):ℂ) • γ 0:=by
  unfold spinHalfWick
  have E(p:D×D)(hp:p∈pairs):(∑q∈pairs,-((FF κ t p.1 p.2 q.1 q.2:ℝ):ℂ) •
      (γ2 p.1 p.2*freeSpin κ (axis t)*γ2 q.1 q.2))=((8*κ^2/t^7:ℝ):ℂ) • γ 0:=by
    rw [sum_eq_single p]
    · rw [axial_pair_FF κ t ht p p hp hp,if_pos rfl,axial_spin κ t ht]
      simp only [mul_smul_comm,smul_mul_assoc,smul_smul]
      have H: -(((4*κ/t^4:ℝ):ℂ)*flipSign p 0)*((2*κ/t^3:ℝ):ℂ)=((8*κ^2/t^7:ℝ):ℂ)*(-flipSign p 0):=by push_cast;ring
      rw [H,←smul_smul,pair_spin_half p hp]
    · intro q hq H;rw [axial_pair_FF κ t ht p q hp hq,if_neg (Ne.symm H),neg_zero,zero_smul]
    · exact fun H=>False.elim (H hp)
  rw [sum_congr rfl E,sum_const]
  have H:pairs.card=6:=by decide
  rw [H,←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  norm_num;congr 1;push_cast;ring
/-- Finite color counting in exactly the free canonical adjoint
coordinates. All color contractions are Kronecker deltas. -/
def colorSpinHalf(d:ℕ)(κ t:ℝ):Mat:=∑p:Fin d,∑q:Fin d,
     ((if p=q then (1:ℂ) else 0)^2) • spinHalfWick κ t
theorem canonical_spin_half_axial(d:ℕ)(t:ℝ)(ht:t≠0):
    colorSpinHalf d (1/(4*Real.pi^2)) t=((3*(d:ℝ)/(Real.pi^4*t^7):ℝ):ℂ) • γ 0:=by
  unfold colorSpinHalf
  have E(p:Fin d):(∑q:Fin d,((if p=q then (1:ℂ) else 0)^2) • spinHalfWick (1/(4*Real.pi^2)) t)=spinHalfWick (1/(4*Real.pi^2)) t:=by
    rw [sum_eq_single p]
    · simp
    · intro q hq H;simp [Ne.symm H]
    · simp
  simp_rw [E]
  simp only [sum_const,card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ]
  rw [actual_spin_half_axial _ t ht,smul_smul]
  congr 1;push_cast
  have T:(t:ℂ)≠0:=by exact_mod_cast ht
  have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  field_simp [T,P] <;>ring
#print axioms actual_spin_half_axial
#print axioms canonical_spin_half_axial
end AdS5CFT4.Protected.RS5.FreeCurrent
