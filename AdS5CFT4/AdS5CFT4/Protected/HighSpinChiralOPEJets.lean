import AdS5CFT4.Protected.HighSpinWickJets

/-! Selected chiral primary three-point free contractions. This uses
the actual null-polarized derivative at arbitrary transverse
displacement, not only its special axial mixed contraction. The
axial separation t is held fixed and nonzero to make every real
coordinate function smooth on the transverse slice. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin
open AdS5CFT4.Gauge Finset Complex
open scoped BigOperators
theorem plus_closed(t:ℝ)(ht:t≠0)(k:ℕ):
    jet zPlus k (invQ t ht)=((-2:ℂ)^k*(k.factorial:ℂ)) • term t ht k 0 (k+1):=by
  induction k with
  | zero=>simp [jet_zero,term]
  | succ k ih=>
    rw [jet_succ,ih,map_smul,Dplus_term]
    simp only [Nat.cast_zero,mul_zero,zero_smul,zero_sub,smul_neg,smul_smul]
    simp only [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,←neg_smul]
    have E: -((-2:ℂ)^k*(k.factorial:ℂ)*(2*((k:ℂ)+1)))=
      (-2:ℂ)^k*(-2)*(((k:ℂ)+1)*(k.factorial:ℂ)):=by ring
    rw [E]
def transverse (x:Point):ℂ:=(x 1:ℂ)+I*(x 2:ℂ)
def distanceQ (t:ℝ)(x:Point):ℂ:=(t^2+x 1^2+x 2^2:ℝ)
def sourceFactor(t:ℝ)(x:Point):ℂ:=transverse x/distanceQ t x
lemma term_eval(t:ℝ)(ht:t≠0)(k r:ℕ)(x:Point):
    evaluate x (term t ht k 0 r)=transverse x^k*((distanceQ t x)⁻¹)^r:=by
  unfold term
  have M(f g:F):evaluate x (f*g)=evaluate x f*evaluate x g:=rfl
  have P(f:F)(n:ℕ):evaluate x (f^n)=(evaluate x f)^n:=map_pow (AdS5CFT4.Gauge.ev x) f n
  have U:evaluate x uCoord=transverse x:=rfl
  have Q:evaluate x (invQ t ht)=(distanceQ t x)⁻¹:=by
    change ((Qplane t).val x)⁻¹=_;rw [Qplane_read];rfl
  rw [M,M,P,P,P,U,Q,pow_zero,mul_one]
theorem true_chiral_jet(t:ℝ)(ht:t≠0)(x:Point)(κ:ℂ)(k:ℕ):
    evaluate x (jet zPlus k (κ • invQ t ht))=
     κ*(-2:ℂ)^k*(k.factorial:ℂ)*sourceFactor t x^k/distanceQ t x:=by
  rw [jet_smul,plus_closed, map_smul,map_smul,term_eval]
  unfold sourceFactor
  rw [div_pow,pow_succ (_⁻¹),inv_pow]
  simp only [smul_eq_mul,div_eq_mul_inv]
  ring
#print axioms true_chiral_jet
end AdS5CFT4.Protected.HighSpin
