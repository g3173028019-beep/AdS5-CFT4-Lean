import AdS5CFT4.SUSY.SchurJunctionRank
/-! Real local tension balance for planar oriented charge rays:
the complex force is the charge period divided by the same
positive Einstein-frame √Im τ. The equivalence with charge
conservation is exact and does not assume a globally embedded
junction in a curved background. In particular, static local
balance is not sufficient for quantum bound-state existence. -/
noncomputable section
open Matrix UpperHalfPlane BigOperators
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.SUSY.IIBSpin
open AdS5CFT4.Moduli

def junctionTension(p q:ℤ)(τ:ℍ):ℝ:=Real.sqrt (einsteinTensionSq p q τ)
def junctionForce(p q:ℤ)(τ:ℍ):ℂ:=(junctionTension p q τ:ℂ)*chargePhase p q τ
lemma tension_period(p q:ℤ)(τ:ℍ):
 junctionTension p q τ=‖chargePeriod p q τ‖/Real.sqrt τ.im:=by
 rw [junctionTension,einsteinTensionSq,Complex.normSq_eq_norm_sq,
  Real.sqrt_div (by positivity),Real.sqrt_sq (norm_nonneg _)]
theorem actual_force(p q:ℤ)(τ:ℍ)(h:p≠0 ∨ q≠0):
 junctionForce p q τ=chargePeriod p q τ/(Real.sqrt τ.im:ℂ):=by
 rw [junctionForce,tension_period,chargePhase,unitPhase]
 push_cast
 have hz:((‖chargePeriod p q τ‖:ℝ):ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr (charge_nonzero p q τ h)
 have ht:((Real.sqrt τ.im:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 τ.im_pos).ne'
 field_simp [hz,ht]
lemma sum_charge_period{I:Type*}[Fintype I](p q:I→ℤ)(τ:ℍ):
 ∑i,chargePeriod (p i) (q i) τ=chargePeriod (∑i,p i) (∑i,q i) τ:=by
 simp only [chargePeriod,Finset.sum_sub_distrib,←Finset.sum_mul,Int.cast_sum]
theorem forces_balance_iff{I:Type*}[Fintype I](p q:I→ℤ)(τ:ℍ)
 (h:∀i,p i≠0 ∨ q i≠0):
 (∑i,junctionForce (p i) (q i) τ)=0↔(∑i,p i)=0 ∧ (∑i,q i)=0:=by
 simp_rw [actual_force _ _ τ (h _)]
 rw [←Finset.sum_div,sum_charge_period]
 have ht:((Real.sqrt τ.im:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 τ.im_pos).ne'
 constructor
 · intro H
   have E:chargePeriod (∑i,p i) (∑i,q i) τ=0:=(div_eq_zero_iff.mp H).resolve_right ht
   constructor
   · by_contra P;exact charge_nonzero _ _ τ (Or.inl P) E
   · by_contra Q;exact charge_nonzero _ _ τ (Or.inr Q) E
 · rintro ⟨A,B⟩;rw [A,B];simp [chargePeriod]

lemma phase_period_re(p q:ℤ)(τ:ℍ):
 (chargePhase p q τ).re=((p:ℝ)-(q:ℝ)*τ.re)/‖chargePeriod p q τ‖:=by
 rw [chargePhase,unitPhase,Complex.div_ofReal_re]
 simp [chargePeriod,Complex.mul_re]
lemma phase_period_im(p q:ℤ)(τ:ℍ):
 (chargePhase p q τ).im=(-(q:ℝ)*τ.im)/‖chargePeriod p q τ‖:=by
 rw [chargePhase,unitPhase,Complex.div_ofReal_im]
 simp [chargePeriod,Complex.mul_im,neg_mul]

/-- The literal determinant of the two spatial tangent vectors
is proportional to the integer electric/magnetic pairing. -/
theorem junction_cross(p q r s:ℤ)(τ:ℍ)(h₁:p≠0 ∨ q≠0)(h₂:r≠0 ∨ s≠0):
 (chargePhase p q τ).re*(chargePhase r s τ).im-
 (chargePhase p q τ).im*(chargePhase r s τ).re=
 ((q:ℝ)*(r:ℝ)-(p:ℝ)*(s:ℝ))*τ.im/(‖chargePeriod p q τ‖*‖chargePeriod r s τ‖):=by
 rw [phase_period_re,phase_period_re,phase_period_im,phase_period_im]
 have A:‖chargePeriod p q τ‖≠0:=norm_ne_zero_iff.mpr (charge_nonzero p q τ h₁)
 have B:‖chargePeriod r s τ‖≠0:=norm_ne_zero_iff.mpr (charge_nonzero r s τ h₂)
 field_simp [A,B]
 ring
lemma junction_nonparallel(p q r s:ℤ)(τ:ℍ)(h₁:p≠0 ∨ q≠0)(h₂:r≠0 ∨ s≠0)(h:p*s-q*r≠0):
 (chargePhase p q τ)^2≠(chargePhase r s τ)^2:=by
 intro E
 let c:=chargePhase p q τ
 let d:=chargePhase r s τ
 change c^2=d^2 at E
 have F:(c-d)*(c+d)=0:=by linear_combination E
 have Z:c.re*d.im-c.im*d.re=0:=by
  rcases mul_eq_zero.mp F with H|H
  · rw [sub_eq_zero.mp H];ring
  · have J:c= -d:=eq_neg_of_add_eq_zero_left H
    rw [J,Complex.neg_re,Complex.neg_im];ring
 change (chargePhase p q τ).re*(chargePhase r s τ).im-
  (chargePhase p q τ).im*(chargePhase r s τ).re=0 at Z
 rw [junction_cross p q r s τ h₁ h₂] at Z
 have A:‖chargePeriod p q τ‖≠0:=norm_ne_zero_iff.mpr (charge_nonzero p q τ h₁)
 have B:‖chargePeriod r s τ‖≠0:=norm_ne_zero_iff.mpr (charge_nonzero r s τ h₂)
 have G:= (div_eq_zero_iff.mp Z).resolve_right (mul_ne_zero A B)
 have D:((q:ℝ)*(r:ℝ)-(p:ℝ)*(s:ℝ))=0:=(mul_eq_zero.mp G).resolve_right τ.im_pos.ne'
 apply h
 exact_mod_cast (neg_eq_zero.mp (show -((p:ℝ)*(s:ℝ)-(q:ℝ)*(r:ℝ))=0 by linarith))

/-- Physical simultaneous projections at a single regular point,
for all finite outward rays. Nonzero mutual charge pairing of
two legs makes the shared conditions necessary as well as sufficient. -/
theorem junction_all_fixed{I:Type*}[Fintype I](p q:I→ℤ)(τ:ℍ)
 (h:∀i,p i≠0 ∨ q i≠0)(i j:I)(hn:p i*q j-q i*p j≠0)(v:V16):
 (∀k,junctionκ (chargePhase (p k) (q k) τ) (left v)=left v) ↔
 ∃f:jointFixed,f.val.val=v:=by
 constructor
 · intro H
   have E(k:I):junctionQ (chargePhase (p k) (q k) τ) v=v:=by
    apply left_inj_real
    rw [←junction_positive _ (chargePhase_unit _ _ _ (h k))]
    exact H k
   obtain ⟨Q,K⟩:f1Q v=v ∧ junctionK *ᵥ v=Complex.I • v:=
     (junction_two_exact _ _ (chargePhase_unit _ _ _ (h i)) (chargePhase_unit _ _ _ (h j))
       (junction_nonparallel _ _ _ _ _ (h i) (h j) hn) v).mp ⟨E i,E j⟩
   let f:f1Fixed:=⟨v,Q⟩
   exact ⟨⟨f,(jointFixed_physical f).mpr K⟩,rfl⟩
 · rintro ⟨f,rfl⟩ k
   rw [junction_positive _ (chargePhase_unit _ _ _ (h k)),
       junction_common _ (chargePhase_unit _ _ _ (h k)) _ f.val.property
        ((jointFixed_physical f.val).mp f.property)]

theorem junction_local_quarter_dimension:Module.finrank ℝ jointFixed=8:=joint_real_dim
#print axioms actual_force
#print axioms forces_balance_iff
#print axioms junction_nonparallel
#print axioms junction_all_fixed
#print axioms junction_local_quarter_dimension
end AdS5CFT4.SUSY.IIBSpin
