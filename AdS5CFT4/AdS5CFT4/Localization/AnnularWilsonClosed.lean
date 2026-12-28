import AdS5CFT4.Localization.AnnularWilsonBessel
/-! # Closed planar coincident Wilson cylinder at unequal fixed sources
The positive angular series is reduced by an exact Bessel recurrence
and a genuinely vanishing finite-cutoff boundary. The normalization
is that of unnormalized traces in Wigner eigenvalue coordinates.
Independent string-loop worldsheet dynamics is not part of this result. -/
noncomputable section
open Filter Finset Real
open scoped Topology
namespace AdS5CFT4.Localization.Annular

theorem bessel_term_bound{u:ℝ}(U:0≤u)(d j:ℕ):
    besselTerm u d j≤expCoeff u d*expCoeff (u^2) j:=by
  unfold besselTerm expCoeff
  rw [pow_add,pow_mul,div_mul_div_comm]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have H:(d.factorial:ℝ)≤(d+j).factorial:=by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right d j)
  nlinarith [mul_le_mul_of_nonneg_left H (show 0≤(j.factorial:ℝ) by positivity)]

theorem bessel_summable{u:ℝ}(U:0≤u)(d:ℕ):Summable (besselTerm u d):=
  ((exp_coeff_sum (u^2)).summable.mul_left (expCoeff u d)).of_nonneg_of_le
    (fun j↦by unfold besselTerm;positivity) (bessel_term_bound U d)

theorem bessel_term_shift{u:ℝ}(U:0<u)(d j:ℕ):
    besselTerm u d (j+1)-((d:ℝ)+1)/u*besselTerm u (d+1) (j+1)=besselTerm u (d+2) j:=by
  unfold besselTerm
  rw [show d+2*(j+1)=d+2*j+2 by omega,show d+1+2*(j+1)=d+2*j+2+1 by omega,
    show d+2+2*j=d+2*j+2 by omega,show d+(j+1)=d+j+1 by omega,
    show d+1+(j+1)=d+j+1+1 by omega,show d+2+j=d+j+1+1 by omega,
    Nat.factorial_succ j,Nat.factorial_succ (d+j+1),pow_succ u (d+2*j+2)]
  push_cast
  field_simp [U.ne']
  ring

theorem bessel_zero_shift{u:ℝ}(U:0<u)(d:ℕ):
    besselTerm u d 0-((d:ℝ)+1)/u*besselTerm u (d+1) 0=0:=by
  unfold besselTerm
  simp only [mul_zero,add_zero,Nat.factorial_zero,Nat.cast_one,one_mul]
  rw [Nat.factorial_succ d,pow_succ]
  push_cast
  field_simp [U.ne'] 
  ring

theorem bessel_ladder{u:ℝ}(U:0<u)(d:ℕ):
    besselI u (d+2)=besselI u d-((d:ℝ)+1)/u*besselI u (d+1):=by
  unfold besselI
  rw [←tsum_mul_left,←(bessel_summable U.le d).tsum_sub ((bessel_summable U.le (d+1)).mul_left _)]
  have H:Summable (fun j↦besselTerm u d j-((d:ℝ)+1)/u*besselTerm u (d+1) j):=
    (bessel_summable U.le d).sub ((bessel_summable U.le (d+1)).mul_left _)
  rw [H.tsum_eq_zero_add,bessel_zero_shift U,zero_add]
  simp_rw [bessel_term_shift U]

theorem bessel_bound{u:ℝ}(U:0≤u)(d:ℕ):
    besselI u d≤expCoeff u d*Real.exp (u^2):=by
  have H:=((exp_coeff_sum (u^2)).mul_left (expCoeff u d))
  rw [←H.tsum_eq]
  exact (bessel_summable U d).tsum_le_tsum (bessel_term_bound U d) H.summable

theorem bessel_decay{u:ℝ}(U:0≤u):Tendsto (besselI u) atTop (𝓝 0):=by
  have H:=((exp_coeff_sum u).summable.tendsto_atTop_zero).mul_const (Real.exp (u^2))
  simp only [zero_mul] at H
  exact squeeze_zero (fun d↦tsum_nonneg (fun j↦by unfold besselTerm;positivity)) (bessel_bound U) H

def cylinderBoundary(u v:ℝ)(d:ℕ):ℝ:=
  besselI u d*besselI v (d+1)+besselI v d*besselI u (d+1)

theorem boundary_decay{u v:ℝ}(U:0≤u)(V:0≤v):
    Tendsto (cylinderBoundary u v) atTop (𝓝 0):=by
  have A:=bessel_decay U
  have B:=bessel_decay V
  have C:=A.comp (tendsto_add_atTop_nat 1)
  have D:=B.comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun d:ℕ↦besselI u d*besselI v (d+1)+besselI v d*besselI u (d+1)) atTop (𝓝 0)
  simpa [Function.comp_def] using (A.mul D).add (B.mul C)

theorem cylinder_telescope{u v:ℝ}(U:0<u)(V:0<v)(d:ℕ):
    (u⁻¹+v⁻¹)*(((d:ℝ)+1)*besselI u (d+1)*besselI v (d+1))=
      cylinderBoundary u v d-cylinderBoundary u v (d+1):=by
  unfold cylinderBoundary
  rw [show d+1+1=d+2 by omega,bessel_ladder U d,bessel_ladder V d]
  simp only [div_eq_mul_inv]
  ring

theorem sum_cylinder_telescope{u v:ℝ}(U:0<u)(V:0<v)(K:ℕ):
    (u⁻¹+v⁻¹)*(∑d∈range K,((d:ℝ)+1)*besselI u (d+1)*besselI v (d+1))=
      cylinderBoundary u v 0-cylinderBoundary u v K:=by
  induction K with
  | zero=>simp
  | succ K ih=>
    rw [sum_range_succ,mul_add,ih,cylinder_telescope U V K]
    ring

theorem cylinder_closed{u v:ℝ}(U:0<u)(V:0<v):
    (∑'d:ℕ,((d:ℝ)+1)*besselI u (d+1)*besselI v (d+1))=
      u*v/(u+v)*(besselI u 0*besselI v 1+besselI v 0*besselI u 1):=by
  have S:=cylinder_mode_summable U.le V.le
  change Summable (fun k:ℕ↦((k:ℝ)+1)*angularMode u (k+1:ℕ)*angularMode v (k+1:ℕ)) at S
  simp_rw [angular_bessel] at S
  have A:=S.hasSum.tendsto_sum_nat.const_mul (u⁻¹+v⁻¹)
  have B: Tendsto (fun K:ℕ↦cylinderBoundary u v 0-cylinderBoundary u v K) atTop (𝓝 (cylinderBoundary u v 0)):=by
    simpa using (boundary_decay U.le V.le).const_sub (cylinderBoundary u v 0)
  simp_rw [sum_cylinder_telescope U V] at A
  have H:=tendsto_nhds_unique A B
  unfold cylinderBoundary at H
  have J:u+v≠0:=(add_pos U V).ne'
  rw [←H]
  field_simp [U.ne',V.ne',J]
  ring

theorem actual_wilson_closed{u v:ℝ}(U:0<u)(V:0<v):
    Tendsto (fun n:ℕ↦wilsonConnected n u v) atTop
      (𝓝 (u*v/(u+v)*(besselI u 0*besselI v 1+besselI v 0*besselI u 1))) := by
  rw [←cylinder_closed U V]
  exact actual_wilson_bessel_series U.le V.le

#print axioms actual_wilson_closed
end AdS5CFT4.Localization.Annular
