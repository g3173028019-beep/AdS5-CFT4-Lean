import AdS5CFT4.Localization.AnnularWilsonSignedModes
import AdS5CFT4.Localization.AnnularWilsonClosed
/-! # Unequal-sign closed cylinder and the true opposite-source endpoint
The exact Bessel parity and recurrence telescope the mixed-sign series.
When v=-u the ordinary divided formula is 0/0. A separate weighted
alternating telescope computes the finite value, without dividing by
u+v or assuming uniform strong coupling. -/
open Real Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.Annular

theorem bessel_term_negative(u:ℝ)(d j:ℕ):
    besselTerm (-u) d j=(-1:ℝ)^d*besselTerm u d j:=by
  unfold besselTerm
  rw [show -u=(-1:ℝ)*u by ring,mul_pow,pow_add (-1:ℝ) d,pow_mul (-1:ℝ) 2]
  norm_num
  ring

theorem bessel_negative(u:ℝ)(d:ℕ):besselI (-u) d=(-1:ℝ)^d*besselI u d:=by
  unfold besselI
  simp_rw [bessel_term_negative]
  rw [tsum_mul_left]

theorem bessel_abs_value(u:ℝ)(d:ℕ):|besselI u d|=besselI |u| d:=by
  rcases le_or_gt 0 u with U|U
  · rw [abs_of_nonneg U,abs_of_nonneg (tsum_nonneg (fun j↦by unfold besselTerm;positivity))]
  · have H:0≤-u:=by linarith
    rw [abs_of_neg U,show u=-(-u) by ring,bessel_negative,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (tsum_nonneg (fun j↦by unfold besselTerm;positivity))]
    simp

theorem bessel_decay_real(u:ℝ):Tendsto (besselI u) atTop (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs,bessel_abs_value] using bessel_decay (u:=|u|) (abs_nonneg u)

theorem bessel_ladder_real{u:ℝ}(U:u≠0)(d:ℕ):
    besselI u (d+2)=besselI u d-((d:ℝ)+1)/u*besselI u (d+1):=by
  rcases lt_or_gt_of_ne U with H|H
  · have E(k:ℕ):besselI u k=(-1:ℝ)^k*besselI (-u) k:=by
      simpa only [neg_neg] using bessel_negative (-u) k
    have P:0< -u:=by linarith
    rw [E (d+2),E d,E (d+1),bessel_ladder P,pow_add (-1:ℝ) d,pow_succ (-1:ℝ) d]
    norm_num
    field_simp [U] <;> ring
  · exact bessel_ladder H d

theorem boundary_decay_real(u v:ℝ):Tendsto (cylinderBoundary u v) atTop (𝓝 0):=by
  have A:=bessel_decay_real u
  have B:=bessel_decay_real v
  have C:=A.comp (tendsto_add_atTop_nat 1)
  have D:=B.comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun d:ℕ↦besselI u d*besselI v (d+1)+besselI v d*besselI u (d+1)) atTop (𝓝 0)
  simpa [Function.comp_def] using (A.mul D).add (B.mul C)

theorem signed_telescope{u v:ℝ}(U:u≠0)(V:v≠0)(d:ℕ):
    (u⁻¹+v⁻¹)*(((d:ℝ)+1)*besselI u (d+1)*besselI v (d+1))=
      cylinderBoundary u v d-cylinderBoundary u v (d+1):=by
  unfold cylinderBoundary
  rw [show d+1+1=d+2 by omega,bessel_ladder_real U d,bessel_ladder_real V d]
  simp only [div_eq_mul_inv];ring

theorem signed_sum_telescope{u v:ℝ}(U:u≠0)(V:v≠0)(K:ℕ):
    (u⁻¹+v⁻¹)*(∑d∈range K,((d:ℝ)+1)*besselI u (d+1)*besselI v (d+1))=
      cylinderBoundary u v 0-cylinderBoundary u v K:=by
  induction K with
  | zero => simp
  | succ K ih =>rw [sum_range_succ,mul_add,ih,signed_telescope U V K];ring

theorem signed_closed{u v:ℝ}(U:u≠0)(V:v≠0)(W:u+v≠0):
    besselCylinder u v=u*v/(u+v)*(besselI u 0*besselI v 1+besselI v 0*besselI u 1):=by
  have A:=(signed_bessel_summable u v).hasSum.tendsto_sum_nat.const_mul (u⁻¹+v⁻¹)
  have B:Tendsto (fun K:ℕ↦cylinderBoundary u v 0-cylinderBoundary u v K) atTop (𝓝 (cylinderBoundary u v 0)):=by
    simpa using (boundary_decay_real u v).const_sub (cylinderBoundary u v 0)
  simp_rw [signed_sum_telescope U V] at A
  have H:=tendsto_nhds_unique A B
  unfold cylinderBoundary at H
  unfold besselCylinder
  rw [←H]
  field_simp [U,V,W]
  ring

def oppositeBoundary(u:ℝ)(d:ℕ):ℝ:=
  (-1:ℝ)^d*(u*(2*(d:ℝ)+1)*besselI u d*besselI u (d+1)-
    2*u^2*(besselI u d^2-besselI u (d+1)^2))

theorem opposite_telescope{u:ℝ}(U:0<u)(d:ℕ):
    ((d:ℝ)+1)*besselI u (d+1)*besselI (-u) (d+1)=
      oppositeBoundary u d-oppositeBoundary u (d+1):=by
  rw [bessel_negative]
  unfold oppositeBoundary
  rw [show d+1+1=d+2 by omega,bessel_ladder U d,pow_succ (-1:ℝ) d]
  push_cast
  field_simp [U.ne'] <;> ring

theorem opposite_sum{u:ℝ}(U:0<u)(K:ℕ):
    (∑d∈range K,((d:ℝ)+1)*besselI u (d+1)*besselI (-u) (d+1))=
      oppositeBoundary u 0-oppositeBoundary u K:=by
  induction K with
  | zero =>simp
  | succ K ih=>rw [sum_range_succ,ih,opposite_telescope U K];ring

theorem oppositeBoundary_decay{u:ℝ}(U:0<u):
    Tendsto (oppositeBoundary u) atTop (𝓝 0):=by
  have S(d:ℕ):0≤besselI u d:=tsum_nonneg (fun j↦by unfold besselTerm;positivity)
  have B(d:ℕ):((d:ℝ)+1)*besselI u (d+1)≤u*besselI u d:=by
    have H:=bessel_ladder U d
    have E:=S (d+2)
    have F:=mul_nonneg U.le E
    have J:=congrArg (fun x:ℝ↦u*x) H
    field_simp [U.ne'] at J
    nlinarith only [J,F]
  have H(d:ℕ):|oppositeBoundary u d|≤
      2*u^2*besselI u d^2+2*u^2*(besselI u d^2+besselI u (d+1)^2):=by
    have J:u*(2*(d:ℝ)+1)*besselI u d*besselI u (d+1)≤2*u^2*besselI u d^2:=by
      have P:=S d
      have Q:=S (d+1)
      nlinarith only [mul_le_mul_of_nonneg_left (B d) (show 0≤2*u*besselI u d by positivity),
        show 0≤u*besselI u d*besselI u (d+1) by positivity]
    have P:=S d
    have Q:=S (d+1)
    unfold oppositeBoundary
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by positivity : 0≤u*(2*(d:ℝ)+1)*besselI u d*besselI u (d+1)),
      abs_mul,abs_of_nonneg (by positivity : 0≤2*u^2)]
    refine add_le_add J (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)])
  have A:=(bessel_decay U.le).pow 2
  have B':=((bessel_decay U.le).comp (tendsto_add_atTop_nat 1)).pow 2
  have T:=(A.const_mul (2*u^2)).add ((A.add B').const_mul (2*u^2))
  simp only [zero_pow (by decide:2≠0),mul_zero,add_zero] at T
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun d↦norm_nonneg _) (fun d↦by rw [Real.norm_eq_abs];exact H d) T

theorem opposite_closed{u:ℝ}(U:0<u):
    besselCylinder u (-u)=u*besselI u 0*besselI u 1-2*u^2*(besselI u 0^2-besselI u 1^2):=by
  have A:=(signed_bessel_summable u (-u)).hasSum.tendsto_sum_nat
  have B:Tendsto (fun K:ℕ↦oppositeBoundary u 0-oppositeBoundary u K) atTop (𝓝 (oppositeBoundary u 0)):=by
    simpa using (oppositeBoundary_decay U).const_sub (oppositeBoundary u 0)
  simp_rw [opposite_sum U] at A
  have H:=tendsto_nhds_unique A B
  unfold besselCylinder
  rw [H]
  simp [oppositeBoundary]

theorem actual_opposite_signed{u:ℝ}(U:0<u):
    Tendsto (fun n:ℕ↦wilsonConnected n u (-u)) atTop
      (𝓝 (u*besselI u 0*besselI u 1-2*u^2*(besselI u 0^2-besselI u 1^2))):=by
  rw [←opposite_closed U];exact actual_signed_bessel_series u (-u)

#print axioms signed_closed
#print axioms opposite_closed
#print axioms actual_opposite_signed
end AdS5CFT4.Localization.Annular
