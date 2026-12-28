import AdS5CFT4.Localization.LargeChargeRadialArcsine
/-! Explicit exact diagonal arcsine moments through independently
measured compact cosine powers, and their original true normalized
Laguerre heavy-state moment endpoint. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Interval
namespace AdS5CFT4.Localization.LargeChargeRadial
open SchurGas
def trig(n:ℕ):ℝ:=∫x in (0:ℝ)..π,cos x^n
lemma trig_recurrence(n:ℕ):trig (n+2)=((n:ℝ)+1)/((n:ℝ)+2)*trig n:=by
  unfold trig
  rw [integral_cos_pow]
  simp
lemma trig_factorial(p:ℕ):
    trig (2*p)=π*((2*p).factorial:ℝ)/(4^p*(p.factorial:ℝ)^2):=by
  induction p with
  | zero=>simp [trig]
  | succ p ih=>
    rw [show 2*(p+1)=2*p+2 by omega,trig_recurrence,ih,
        Nat.factorial_succ (2*p+1),Nat.factorial_succ (2*p),Nat.factorial_succ p,pow_succ (4:ℝ)]
    push_cast
    field_simp (disch:=positivity)
    ring
lemma compact_moment(p:ℕ):
    (∫x,(2+2*cos (2*π*x))^p ∂circle)=4^p/π*trig (2*p):=by
  unfold circle
  rw [←intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)]
  have E(x:ℝ):(2+2*cos (2*π*x))^p=4^p*cos (π*x)^(2*p):=by
    rw [show 2*π*x=2*(π*x) by ring,cos_two_mul]
    rw [show 2+2*(2*cos (π*x)^2-1)=4*cos (π*x)^2 by ring,mul_pow,pow_mul]
  simp_rw [E,intervalIntegral.integral_const_mul]
  have H:=intervalIntegral.integral_comp_mul_right (f:=fun θ:ℝ↦cos θ^(2*p))
    (a:=0) (b:=1) (c:=π) Real.pi_ne_zero
  simp [trig] at H ⊢
  simp_rw [mul_comm π] 
  rw [H]
  ring
theorem central_binomial(p:ℕ):walk p 0=((2*p).choose p:ℝ):=by
  rw [←true_arcsine_moment,compact_moment,trig_factorial]
  have E:((2*p).choose p:ℝ)*(p.factorial:ℝ)^2=((2*p).factorial:ℝ):=by
    have H:=Nat.choose_mul_factorial_mul_factorial (n:=2*p) (k:=p) (by omega)
    rw [show 2*p-p=p by omega] at H
    exact_mod_cast (by simpa [pow_two,mul_assoc] using H : (2*p).choose p*p.factorial^2=(2*p).factorial)
  field_simp [Real.pi_ne_zero,show (p.factorial:ℝ)≠0 by positivity]
  rw [←E]
  ring
open TTStarRadialMeasure TTStarLaguerreTower TTStarHankel MassLocal Polynomial
theorem exact_moment_limit{N:ℕ}(N2:1<N)(p:ℕ):
    Tendsto (fun j:ℕ↦Rread N2 ((Polynomial.C ((j:ℝ)⁻¹)*Polynomial.X)^p*(Lp N j)^2)/
      h (shape N) j) atTop (𝓝 ((2*p).choose p:ℝ)):=by
  rw [←central_binomial];exact radial_moment_limit N2 p
#print axioms exact_moment_limit
end AdS5CFT4.Localization.LargeChargeRadial
