import AdS5CFT4.Protected.HKLLCompactExponential

/-! Every compact-ball moment satisfies the Bessel recurrence,
with actual Gamma factors and the odd moments exactly zero.
For the actual entire integral, this identity implies the
normalizable branch differential equation; no formal interchange
of an unproved sum and derivative is used. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open Real Complex MeasureTheory Set Filter
open scoped BigOperators Topology

lemma raw_zero(d:ℝ)(hd:3<d)(v:V4):
    rawM d v 0=(π:ℂ)^2*(Real.Gamma (d-3):ℂ)/(Real.Gamma (d-1):ℂ):=by
  have H:=compact_even d hd v 0
  simpa [rawM] using H
lemma raw_one(d:ℝ)(hd:3<d)(v:V4):rawM d v 1=0:=by
  simpa [rawM] using compact_odd d hd v 0
lemma even_recur(d:ℝ)(hd:3<d)(v:V4)(m:ℕ):
    (2*(m:ℂ)+2*(d:ℂ)-2)*rawM d v (2*m+2)=
      (2*(m:ℂ)+1)*bilinear v v*rawM d v (2*m):=by
  rw [show 2*m+2=2*(m+1) by omega,rawM,rawM,compact_even d hd v (m+1),compact_even d hd v m]
  have G:0<d-1+(m:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have A:Real.Gamma (d-1+((m+1:ℕ):ℝ))=(d-1+(m:ℝ))*Real.Gamma (d-1+(m:ℝ)):=by
    push_cast
    rw [show d-1+((m:ℝ)+1)=(d-1+(m:ℝ))+1 by ring,Real.Gamma_add_one G.ne']
  rw [A,show 2*(m+1)=(2*m+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  rw [pow_succ,pow_succ]
  have G0:(Real.Gamma (d-1+(m:ℝ)):ℂ)≠0:=by exact_mod_cast (Real.Gamma_pos_of_pos G).ne'
  have F:(m.factorial:ℂ)≠0:=by positivity
  have H:(m:ℂ)+1≠0:=by exact_mod_cast (show (m:ℝ)+1≠0 by positivity)
  have J:(d:ℂ)-1+(m:ℂ)≠0:=by exact_mod_cast G.ne'
  field_simp [G0,F,H,J]
  ring
theorem raw_recurrence(d:ℝ)(hd:3<d)(v:V4)(n:ℕ):
    ((n:ℂ)+2*(d:ℂ)-2)*rawM d v (n+2)=
      ((n:ℂ)+1)*bilinear v v*rawM d v n:=by
  have E:n%2=0∨n%2=1:=by omega
  rcases E with E|E
  · have H:n=2*(n/2):=by omega
    conv_lhs=>rw [H]
    conv_rhs=>rw [H]
    push_cast
    exact even_recur d hd v (n/2)
  · have H:n=2*(n/2)+1:=by omega
    have O:rawM d v n=0:=by rw [H,rawM,compact_odd d hd]
    have J:rawM d v (n+2)=0:=by rw [show n+2=2*(n/2+1)+1 by omega,rawM,compact_odd d hd]
    rw [O,J,mul_zero,mul_zero]
lemma wave_at_zero(d:ℝ)(hd:3<d)(v:V4):
    waveDef d v 0 0=(π:ℂ)^2*(Real.Gamma (d-3):ℂ)/(Real.Gamma (d-1):ℂ):=by
  have H:=actual_exponential_series d hd v 0 0
  unfold waveDef at *
  simpa [rawM,compactMoment,volumeWeight] using raw_zero d hd v
lemma wave1_at_zero(d:ℝ)(hd:3<d)(v:V4):waveDef d v 1 0=0:=by
  simpa [waveDef,rawM,compactMoment,volumeWeight] using raw_one d hd v
lemma wave_shift(d:ℝ)(hd:3<d)(v:V4)(z:ℂ):
    HasSum (fun n=>z^(n+1)/((n+1).factorial:ℂ)*rawM d v (n+2)) (waveDef d v 1 z):=by
  have H:=actual_exponential_series d hd v z 1
  have J:=(hasSum_nat_add_iff' 1).mpr H
  simpa [Finset.sum_range_one,raw_one d hd v,add_comm,add_left_comm,add_assoc] using J
theorem actual_bessel_ODE(d:ℝ)(hd:3<d)(v:V4)(z:ℂ):
    z*waveDef d v 2 z+(2*(d:ℂ)-3)*waveDef d v 1 z=
      z*bilinear v v*waveDef d v 0 z:=by
  have A:=(actual_exponential_series d hd v z 2).mul_left z
  have B:=(wave_shift d hd v z).mul_left (2*(d:ℂ)-3)
  have C:=(actual_exponential_series d hd v z 0).mul_left (z*bilinear v v)
  have H:=A.add B
  have E(n:ℕ):
      z*(z^n/(n.factorial:ℂ)*rawM d v (2+n))+
      (2*(d:ℂ)-3)*(z^(n+1)/((n+1).factorial:ℂ)*rawM d v (n+2))=
      (z*bilinear v v)*(z^n/(n.factorial:ℂ)*rawM d v (0+n)):=by
    rw [show 2+n=n+2 by omega,zero_add,Nat.factorial_succ,pow_succ]
    push_cast
    have N:(n:ℂ)+1≠0:=by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
    have F:(n.factorial:ℂ)≠0:=by positivity
    have R:=raw_recurrence d hd v n
    field_simp [F,N]
    linear_combination (z^(n+1))*R
  simp_rw [E] at H
  exact H.unique C
#print axioms raw_recurrence
#print axioms wave_at_zero
#print axioms actual_bessel_ODE
end AdS5CFT4.Protected.HKLL
