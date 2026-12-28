import AdS5CFT4.SUSY.RChannelOrthogonalProjection

/-! Actual paired-identical scalar OPE parity selection.
Under source pair exchange, the ordinary polarization
cross-ratios interchange σ↔τ, i.e. α↦1−α,β↦1−β. The
actual Legendre determinant picks (−1)^(n+m). The spin-ℓ
leading primary contraction reverses sign ℓ times when
the relative coordinate is reversed. Bose exchange thus
requires ℓ+n+m even for a nonzero coefficient in that channel.
This is a leading OPE tensor necessity, not a complete
interacting OPE or analytic continuation theorem. -/
noncomputable section
open Polynomial MeasureTheory
namespace AdS5CFT4.SUSY.RChannel

lemma legv_reflect(n:ℕ)(a:ℝ):legv n (1-a)=(-1:ℝ)^n*legv n a:=by
 unfold legv realLeg
 simp only [eval_map]
 change aeval (1-a) (shiftedLegendre n)=(-1:ℝ)^n*aeval a (shiftedLegendre n)
 simpa using shiftedLegendre_eval_symm n (1-a)

lemma determinant_reflect(n m:ℕ)(a b:ℝ):
 realDet n m (1-a) (1-b)= -((-1:ℝ)^(n+m))*realDet n m a b:=by
 unfold realDet
 simp only [legv_reflect,pow_add,pow_succ]
 ring

/-- Actual R roots, avoiding the apparent coincident-root
pole by restriction to its regular chart. -/
theorem harmonic_reflect(n m:ℕ){a b:ℝ}(ab:a≠b):
 realHarm n m (1-a) (1-b)=(-1:ℝ)^(n+m)*realHarm n m a b:=by
 have E:=weighted_real n m (1-a) (1-b)
 rw [determinant_reflect,←weighted_real,show (1-a)-(1-b)= -(a-b) by ring] at E
 apply mul_left_cancel₀ (sub_ne_zero.mpr ab)
 linear_combination -E

/-- The channel is never identically zero on the regular
real root chart, independently witnessed by its exact norm. -/
theorem harmonic_nonzero_regular(n m:ℕ)(h:m≤n):
 ∃a b:ℝ,a≠b∧realHarm n m a b≠0:=by
 by_contra! H
 have F(a b:ℝ):(a-b)^2*realHarm n m a b*realHarm n m a b=0:=by
  by_cases E:a=b
  · subst b;simp
  · simp [H a b E]
 have Z:weightedGram n m n m=0:=by
  unfold weightedGram
  simp_rw [F,intervalIntegral.integral_zero]
 rw [harmonic_orthonormal n m n m h h] at Z
 simp only [and_self,ite_true] at Z
 have P:0<2/((2*(n:ℝ)+3)*(2*(m:ℝ)+1)):=by positivity
 linarith

/-- Actual selected spin tensor contraction in a relative
direction v (a real linear polarization contraction). -/
def leadingSeed(c:ℝ)(ell n m:ℕ)(v a b:ℝ):ℝ:=
 c*v^ell*realHarm n m a b
lemma exchange_seed(c:ℝ)(ell n m:ℕ)(v a b:ℝ)(ab:a≠b):
 leadingSeed c ell n m (-v) (1-a) (1-b)=
 (-1:ℝ)^(ell+n+m)*leadingSeed c ell n m v a b:=by
 unfold leadingSeed
 rw [harmonic_reflect n m ab,←neg_one_mul v,mul_pow]
 simp only [pow_add]
 ring

theorem bose_spin_selection(c:ℝ)(hc:c≠0)(ell n m:ℕ)(h:m≤n):
 (∀v a b:ℝ,a≠b→leadingSeed c ell n m (-v) (1-a) (1-b)=leadingSeed c ell n m v a b)
 ↔ Even (ell+n+m):=by
 constructor
 · intro H
   obtain ⟨a,b,ab,N⟩:=harmonic_nonzero_regular n m h
   have E:=H 1 a b ab
   rw [exchange_seed c ell n m 1 a b ab] at E
   have ne:leadingSeed c ell n m 1 a b≠0:=by
    simp [leadingSeed,hc,N]
   have P:(-1:ℝ)^(ell+n+m)=1:=by
    apply mul_right_cancel₀ ne
    simpa using E
   exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ)≠1)).mp P
 · intro H v a b ab
   rw [exchange_seed c ell n m v a b ab,H.neg_one_pow,one_mul]

#print axioms harmonic_reflect
#print axioms bose_spin_selection
end AdS5CFT4.SUSY.RChannel
