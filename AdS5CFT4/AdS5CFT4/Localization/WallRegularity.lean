import AdS5CFT4.Localization.WallDamping
/-! # Uniform absolute integrability along a closing FI Weyl-ray
The original recursive quiver is jointly measurable; no regularity
or continuity of its values at coalescing masses is assumed. -/
open Real MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WallRegularity
open WallHyper WallQuiver WallEnvelope WallDamping AdS4CFT3.QuantumGas
theorem Zmeas (n:ℕ):Measurable (fun y:E n × E n ↦Z n y.1 y.2):=by
  induction n with
  |zero=>exact measurable_const
  |succ n ih=>
    let I:=fun (y:E (n+1)×E (n+1)) (x:E n) ↦WallQuiver.inner y.1 (y.2 0) (fun w ↦Z n w (tail y.2)) x
    have U:Measurable fun w:(E (n+1)×E (n+1))×E n ↦(w.2,tail w.1.2):=by unfold tail;fun_prop
    have A:StronglyMeasurable (Function.uncurry I):=by
      apply Measurable.stronglyMeasurable;unfold I Function.uncurry WallQuiver.inner plane hypers Δ c s phase pairProd boltz AdS4CFT3.Oscillatory.char
      fun_prop (disch := first | exact ih.comp U | positivity)
    have B:Measurable fun y:E (n+1)×E (n+1) ↦∫x:E n,I y x:=A.integral_prod_right.measurable
    change Measurable (fun y:E (n+1)×E (n+1) ↦plane (y.2 0) y.1/(n.factorial:ℂ)*(∫x,I y x))
    apply Measurable.mul _ B;unfold plane phase AdS4CFT3.Oscillatory.char;fun_prop
def orbital(n:ℕ)(B:ℝ):=Real.exp ((n+1)*π*B)*(2*Real.exp 1*(n.factorial:ℝ))
def cap (n:ℕ)(B:ℝ)(x:E n):=∏i,orbital n B*boltz (x i)
theorem cap_L1 (n:ℕ)(B:ℝ):Integrable (cap n B):=by
  let f:Fin n→ℝ→ℝ:=fun _ y ↦orbital n B*boltz y
  have H:∀i:Fin n,Integrable (f i) (volume:Measure ℝ):=fun _ ↦boltz_integrable.const_mul _
  exact Integrable.fintype_prod (E:=ℝ) (𝕜:=ℝ) (f:=f) (μ:=fun _:Fin n ↦(volume:Measure ℝ)) H
theorem envelope {n:ℕ}(m:E (n+1))(b p B:ℝ){t:ℝ}(T:0< t)(M:∀j,|m j|≤ B)(x:E n):
  ‖WallQuiver.inner m p (fun y ↦Z n y (line n b t)) x‖≤ cap n B x:=by
  have D:‖WallQuiver.inner m p (fun y ↦Z n y (line n b t)) x‖=
    |Δ x| * ‖(Δ x:ℂ)*Z n x (line n b t)‖*hypers x m:=by
    have H:0≤ hypers x m:=by unfold hypers;apply prod_nonneg;intro i _;apply prod_nonneg;intro j _;exact (hyper_positive _).le
    unfold WallQuiver.inner;rw [sq];simp only [norm_mul,norm_prod,plane,norm_phase,prod_const_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg H];ring
  rw [D];apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (WallEnvelope.bound x b T) (abs_nonneg _)) (by unfold hypers;apply prod_nonneg;intro;intro;apply prod_nonneg;intro;intro;exact (hyper_positive _).le))
  apply le_trans (mul_le_mul_of_nonneg_right (weyl x) (by unfold hypers;apply prod_nonneg;intro;intro;apply prod_nonneg;intro;intro;exact (hyper_positive _).le))
  unfold hypers cap;rw [←prod_mul_distrib]
  apply prod_le_prod₀ (fun i _ ↦mul_nonneg (pow_nonneg (zero_le_one.trans (one_major _)) _) (prod_nonneg fun j _ ↦(hyper_positive _).le));intro i _
  have K:(∏j:Fin (n+1),c (x i-m j))≤(exp (π*B)*exp (-π*|x i|))^(n+1):=by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s:=univ) (fun j _ ↦(hyper_positive (x i-m j)).le) (fun j _ ↦hyper (x:=x i) (M j))
  apply le_trans (mul_le_mul_of_nonneg_left K (pow_nonneg (zero_le_one.trans (one_major _)) _))
  unfold major orbital;rw [mul_pow,mul_pow]
  rw [←exp_natCast_mul,←exp_natCast_mul,←exp_natCast_mul]
  have G:exp ((n:ℝ)*(π*|x i|))*exp ((n+1:ℕ)*(-π*|x i|))=exp (-π*|x i|):=by rw [←exp_add];congr 1;push_cast;ring
  calc _=exp (((n:ℝ)+1)*π*B)*((1+|x i|)^n*exp (-π*|x i|)):=by
         rw [←G];push_cast;ring_nf
       _≤ _:=by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (final_orbital n _) (exp_pos (((n:ℝ)+1)*π*B)).le
end AdS5CFT4.Localization.WallRegularity
