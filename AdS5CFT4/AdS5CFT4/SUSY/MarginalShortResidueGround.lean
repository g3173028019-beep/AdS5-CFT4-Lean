import AdS5CFT4.SUSY.MarginalShortResidueBound
/-! Resolve the nonzero projected-residue condition for actual
external Δ_a<4: s>0 and the true shifted coefficient is strictly
positive. In the Δ_a=2 stress-scalar case its exact ground
read is ℓ, not an arbitrary positive constant. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Filter MarginalDescendant

lemma nullGround_read(a:ℝ){l:ℕ}(hl:0<l):
 nullGround a l=((4-a)/2)^2*coeff 1 ((4-a)/2) (l-1):=by
 unfold nullGround
 rw [actual_scalar_coeff_ground]
 unfold B
 obtain ⟨_,G,S,_,K⟩:=nullPacket_read a hl
 rw [G,S,K]
theorem nullGround_pos_subfour{a:ℝ}(ha:a<4){l:ℕ}(hl:0<l):0<nullGround a l:=by
 rw [nullGround_read a hl]
 unfold coeff
 have S:0<(4-a)/2:=by linarith
 positivity [rise_pos (show 0<1+(4-a)/2 by positivity) (l-1),
    rise_pos (show 0<(2:ℝ)*1 by norm_num) (l-1)]
lemma coeff_1_1(n:ℕ):coeff 1 1 n=(n:ℝ)+1:=by
 unfold coeff
 norm_num only [show (1:ℝ)+1=2 by norm_num,mul_one]
 rw [rise_two,Nat.factorial_succ]
 push_cast
 have P:(n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 have Q:(n:ℝ)+1≠0:=by positivity
 field_simp [P,Q] <;>ring
theorem actual_nullGround_external_two{l:ℕ}(hl:0<l):nullGround 2 l=(l:ℝ):=by
 rw [nullGround_read 2 hl,show (4-2:ℝ)/2=1 by norm_num,coeff_1_1,Nat.cast_sub (by omega:1≤l)]
 norm_num
theorem actual_OPE_shortening_external_two{l:ℕ}(hl:0<l){r:ℝ}(hr:0<r)(hr1:r<1)
    (C2:ℝ→ℝ)(M:ℝ)
    (HP:∀ᶠg in rightZero,0≤C2 g)
    (HB:∀ᶠg in rightZero,physicalAngularFamily (longPacket 2 l g) r (C2 g)≤M):
 ∀ᶠg in rightZero,C2 g/(2*g)≤M/(2*π^4*(l:ℝ)*r^(2*(l:ℝ))):=by
 have H:=actual_OPE_shortening_suppressed 2 hl hr hr1 (nullGround_pos_subfour (by norm_num) hl) C2 M HP HB
 rw [actual_nullGround_external_two hl] at H
 simpa using H
#print axioms actual_nullGround_external_two
#print axioms actual_OPE_shortening_external_two
end AdS5CFT4.SUSY.MarginalSpin
