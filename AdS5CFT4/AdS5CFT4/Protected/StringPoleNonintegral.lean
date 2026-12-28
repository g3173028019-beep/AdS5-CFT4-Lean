import AdS5CFT4.Perturbative.SphereReducedPole

/-! Extend the independently checked sphere Gamma residue from
the first strip 0<b<1 to every real noninteger crossed invariant b.
This is needed for the full physical SO(9) angular domain at each
massive level. The meromorphic Γ continuation, genuine punctured
complex pole, and original reduced amplitude are reused unchanged.
Integer crossed poles are not assigned a value. Their residue
polynomial has a separate continuous extension for integration. -/
noncomputable section
namespace AdS5CFT4.Protected.StringPole
open AdS5CFT4.Perturbative.Sphere
open Complex Filter Finset Set
open scoped Topology

def NonIntegral(b:ℝ):Prop:=∀z:ℤ,b≠(z:ℝ)

lemma minus_nat_np(b:ℝ)(H:NonIntegral b)(n m:ℕ):(b:ℂ)-n≠-m:=by
 intro E
 have A:=congrArg Complex.re E
 simp at A
 apply H ((n:ℤ)-(m:ℤ))
 push_cast
 linarith

lemma nat_minus_np(b:ℝ)(H:NonIntegral b)(n m:ℕ):1+(n:ℂ)-b≠-m:=by
 intro E
 have A:=congrArg Complex.re E
 simp at A
 apply H (1+(n:ℤ)+(m:ℤ))
 push_cast
 linarith

lemma shift_lower(b:ℝ)(H:NonIntegral b)(n:ℕ):
 Gamma (b:ℂ)=Gamma ((b:ℂ)-n)*diskPolynomial n b:=by
 induction n with
 |zero=>simp [diskPolynomial]
 |succ n IH=>
  have R:=Gamma_add_one ((b:ℂ)-(n+1:ℕ)) (by simpa using minus_nat_np b H (n+1) 0)
  rw [show (b:ℂ)-(n+1:ℕ)+1=(b:ℂ)-n by push_cast;ring] at R
  rw [IH,R,diskPolynomial_succ]
  ring

lemma shift_upper(b:ℝ)(H:NonIntegral b)(n:ℕ):
 Gamma (1+(n:ℂ)-b)=Gamma (1-(b:ℂ))*(-1:ℂ)^n*diskPolynomial n b:=by
 induction n with
 |zero=>simp [diskPolynomial]
 |succ n IH=>
  have N:(1+(n:ℂ)-b)≠0:=by simpa using nat_minus_np b H n 0
  have R:=Gamma_add_one (1+(n:ℂ)-b) N
  rw [show 1+(n:ℂ)-b+1=1+((n+1:ℕ):ℂ)-b by push_cast;ring] at R
  rw [R,IH,pow_succ,diskPolynomial_succ]
  push_cast;ring

lemma gamma_noninteger_diff(b:ℝ)(H:NonIntegral b)(n:ℕ):
 ContinuousAt Gamma ((b:ℂ)-n) ∧ ContinuousAt Gamma (1+(n:ℂ)-b):=
 ⟨(differentiableAt_Gamma _ (minus_nat_np b H n)).continuousAt,
  (differentiableAt_Gamma _ (nat_minus_np b H n)).continuousAt⟩

/-- Actual original Gamma quotient residue, including all its
crossed factors, on the entire noninteger real b-domain. -/
theorem full_raw_pole(n:ℕ)(b:ℝ)(H:NonIntegral b):
 Tendsto (fun w:ℂ=>w*gammaContinuation (w-n) b) (𝓝[≠] 0) (𝓝 (rawResidue n b)):=by
 have L:=gamma_pole n
 have T1:Tendsto (fun w:ℂ=>Gamma (1-(w-n)-b)) (𝓝[≠] 0) (𝓝 (Gamma (1+(n:ℂ)-b))):=by
  have Q:=cont_shift (fun w:ℂ=>1-(w-n)-b) (by fun_prop)
  simp only [zero_sub,sub_neg_eq_add] at Q
  exact (gamma_noninteger_diff b H n).2.tendsto.comp Q
 have T2:Tendsto (fun w:ℂ=>Gamma (1-(w-n))) (𝓝[≠] 0) (𝓝 (Gamma (1+(n:ℂ)))):=by
  have Q:=cont_shift (fun w:ℂ=>1-(w-n)) (by fun_prop)
  simp only [zero_sub,sub_neg_eq_add] at Q
  exact (gamma_diff _ (by simp;positivity)).continuousAt.tendsto.comp Q
 have T3:Tendsto (fun w:ℂ=>Gamma (w-n+b)) (𝓝[≠] 0) (𝓝 (Gamma ((b:ℂ)-n))):=by
  have Q:=cont_shift (fun w:ℂ=>w-n+b) (by fun_prop)
  rw [show (0:ℂ)-n+b=(b:ℂ)-n by ring] at Q
  exact (gamma_noninteger_diff b H n).1.tendsto.comp Q
 have DN:Gamma (1+(n:ℂ))*Gamma (1-(b:ℂ))*Gamma ((b:ℂ)-n)≠0:=by
  apply mul_ne_zero
  · apply mul_ne_zero
    · exact Gamma_ne_zero_of_re_pos (by simp;positivity)
    · exact Gamma_ne_zero (by simpa using nat_minus_np b H 0)
  · exact Gamma_ne_zero (minus_nat_np b H n)
 have U:=(((tendsto_const_nhds (x:=(Real.pi:ℂ))).mul L).mul (tendsto_const_nhds (x:=Gamma (b:ℂ)))).mul T1
 have D:= (T2.mul (tendsto_const_nhds (x:=Gamma (1-(b:ℂ))))).mul T3
 have J:=U.div D DN
 change Tendsto (fun w:ℂ=>((Real.pi:ℂ)*puncturedGamma n w*Gamma (b:ℂ)*Gamma (1-(w-n)-b))/
   (Gamma (1-(w-n))*Gamma (1-(b:ℂ))*Gamma (w-n+b))) _ (𝓝 (rawResidue n b)) at J
 exact J.congr' (Eventually.of_forall (fun w=>by unfold puncturedGamma gammaContinuation num den;ring))

theorem full_raw_square(n:ℕ)(b:ℝ)(H:NonIntegral b):
 rawResidue n b=(Real.pi:ℂ)*(diskPolynomial n b/(n.factorial:ℂ))^2:=by
 unfold rawResidue
 rw [shift_lower b H n,shift_upper b H n,add_comm 1 (n:ℂ),Gamma_nat_eq_factorial]
 have A:Gamma ((b:ℂ)-n)≠0:=Gamma_ne_zero (minus_nat_np b H n)
 have B:Gamma (1-(b:ℂ))≠0:=Gamma_ne_zero (by simpa using nat_minus_np b H 0)
 have F:(n.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 have S:(-1:ℂ)^n*(-1:ℂ)^n=1:=by rw [←mul_pow];norm_num
 field_simp [A,B,F]
 have T:(-1:ℂ)^(n*2)=1:=by rw [pow_mul,pow_two,S]
 ring_nf
 rw [T,mul_one]

#print axioms full_raw_pole
#print axioms full_raw_square
end AdS5CFT4.Protected.StringPole
