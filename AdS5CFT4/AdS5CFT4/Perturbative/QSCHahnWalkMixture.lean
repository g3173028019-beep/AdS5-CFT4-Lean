import AdS5CFT4.Perturbative.QSCHahnWalkLimit

/-! Independently identify the limiting moment law with the actual
pushforward of uniform u∈[0,1] and θ∈[0,π] under (u/2) cos θ.
This is an arcsine scale mixture, not a Gaussian or an assumption
of an infinite-chain root spacing. Its moments are computed from
real elementary integrals. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Real MeasureTheory Set Filter
open scoped Interval Topology

private theorem central_factorial(k:ℕ):
    (Nat.choose (2*k) k:ℝ)*(k.factorial:ℝ)^2=((2*k).factorial:ℝ):=by
  have A:=Nat.choose_mul_factorial_mul_factorial (show k≤2*k by omega)
  rw [show 2*k-k=k by omega] at A
  exact_mod_cast (show (2*k).choose k*k.factorial^2=(2*k).factorial by simpa [pow_two,mul_assoc] using A)

theorem central_ratio(k:ℕ):
    ((2*(k+1)).choose (k+1):ℝ)=2*(2*(k:ℝ)+1)*(Nat.choose (2*k) k:ℝ)/((k:ℝ)+1):=by
  have A:=central_factorial k
  have B:=central_factorial (k+1)
  rw [Nat.mul_succ] at B
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_succ,Nat.cast_two] at B
  have F:(k.factorial:ℝ)≠0:=by exact_mod_cast (Nat.factorial_ne_zero k)
  have K:(k:ℝ)+1≠0:=by positivity
  -- Expand (2k+2)! as (2k+2)(2k+1)(2k)!.
  push_cast at B
  rw [←A] at B
  have E:((2*(k+1)).choose (k+1):ℝ)*((k:ℝ)+1)^2=
      (2*(k:ℝ)+2)*(2*(k:ℝ)+1)*(Nat.choose (2*k) k:ℝ):=by
    apply mul_right_cancel₀ (pow_ne_zero 2 F)
    rw [Nat.mul_succ]
    linear_combination B
  have Q:((2*(k+1)).choose (k+1):ℝ)*((k:ℝ)+1)=
      2*(2*(k:ℝ)+1)*(Nat.choose (2*k) k:ℝ):=by
    apply mul_right_cancel₀ K
    linear_combination E
  exact (eq_div_iff K).mpr Q

theorem cosine_even_integral(k:ℕ):
    (∫θ in (0:ℝ)..π,cos θ^(2*k))=π*(Nat.choose (2*k) k:ℝ)/4^k:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [show 2*(k+1)=2*k+2 by omega,integral_cos_pow,ih]
    simp only [sin_pi,sin_zero,mul_zero,sub_self,zero_div,zero_add]
    rw [show 2*k+2=2*(k+1) by omega,central_ratio,pow_succ]
    push_cast
    have K:(k:ℝ)+1≠0:=by positivity
    field_simp [K]
    <;>ring

theorem cosine_odd_integral(k:ℕ):
    (∫θ in (0:ℝ)..π,cos θ^(2*k+1))=0:=by
  let f:ℝ→ℝ:=fun θ=>cos θ^(2*k+1)
  have A:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=π) f π
  simp only [sub_self,sub_zero] at A
  have R:(fun θ=>f (π-θ))=fun θ=>-f θ:=by
    funext θ
    dsimp [f]
    rw [cos_pi_sub]
    simp only [pow_succ,pow_mul,neg_sq]
    ring
  rw [R,intervalIntegral.integral_neg] at A
  exact (show (∫θ in (0:ℝ)..π,f θ)=0 by linarith)

def mixPoint(u θ:ℝ):ℝ:=u/2*cos θ
def mixEval(f:ℝ→ℝ):ℝ:=
    1/π*∫u in (0:ℝ)..1,∫θ in (0:ℝ)..π,f (mixPoint u θ)
def mixMoment(r:ℕ):ℝ:=mixEval (fun x=>x^r)

theorem mixMoment_factored(r:ℕ):mixMoment r=
    ((∫θ in (0:ℝ)..π,cos θ^r)/(π*2^r))*(∫u in (0:ℝ)..1,u^r):=by
  unfold mixMoment mixEval mixPoint
  have E(u:ℝ):(∫θ in (0:ℝ)..π,(u/2*cos θ)^r)=
      ((∫θ in (0:ℝ)..π,cos θ^r)/2^r)*u^r:=by
    simp_rw [mul_pow,intervalIntegral.integral_const_mul,div_pow]
    ring
  simp_rw [E]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem actual_mix_even(k:ℕ):mixMoment (2*k)=
    (Nat.choose (2*k) k:ℝ)/(16^k*(((2*k:ℕ):ℝ)+1)):=by
  rw [mixMoment_factored,cosine_even_integral,integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
  rw [pow_mul]
  norm_num
  field_simp
  rw [pow_two,←mul_pow]
  norm_num

theorem actual_mix_odd(k:ℕ):mixMoment (2*k+1)=0:=by
  rw [mixMoment_factored,cosine_odd_integral,zero_div,zero_mul]

theorem physical_all_moments(r:ℕ):
    Tendsto (fun n=>meanMoment (n+2) r) Filter.atTop (𝓝 (mixMoment r)):=by
  have E:r=2*(r/2)+r%2:=by omega
  by_cases H:r%2=0
  · rw [H,add_zero] at E
    rw [E,actual_mix_even]
    exact actual_all_even_moments _
  · have G:r%2=1:=by omega
    rw [G] at E
    rw [E,actual_mix_odd]
    simp_rw [actual_odd_mean]
    exact tendsto_const_nhds

#print axioms actual_mix_even
#print axioms physical_all_moments
end AdS5CFT4.Perturbative.QSC.Hahn
