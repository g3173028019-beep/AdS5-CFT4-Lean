import AdS5CFT4.Protected.GiantHHLOrbitRecovery
/-! Charge-changing orbit reconstruction. For ΔJ=1 the boundary states
supply exp(−iφ), not a diagonal orbit or a single classical phase. Its
sine part integrates to zero for the selected scalar polarizations,
by an explicit periodic primitive before any Hopf integration. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL
open Real MeasureTheory intervalIntegral
open scoped Interval
lemma sine_weight (a b c d e f:ℂ):
 circular (fun φ=>(sin φ:ℂ)*(a*(cos φ:ℂ)+b)*(c*(cos φ:ℂ)+d)*(e*(cos φ:ℂ)+f))=0:=by
 let A:=a*c*e
 let B:=a*c*f+a*d*e+b*c*e
 let C:=a*d*f+b*c*f+b*d*e
 let D:=b*d*f
 let F:=fun φ:ℝ=> -A*(cos φ:ℂ)^4/4-B*(cos φ:ℂ)^3/3-C*(cos φ:ℂ)^2/2-D*(cos φ:ℂ)
 have der(φ:ℝ):HasDerivAt F ((sin φ:ℂ)*(a*(cos φ:ℂ)+b)*(c*(cos φ:ℂ)+d)*(e*(cos φ:ℂ)+f)) φ:=by
  have v:HasDerivAt (fun t:ℝ=>(cos t:ℂ)) (-(sin φ:ℂ)) φ:=by simpa using (hasDerivAt_cos φ).ofReal_comp
  apply ((((((v.pow 4).const_mul (-A)).div_const 4).sub (((v.pow 3).const_mul B).div_const 3)).sub (((v.pow 2).const_mul C).div_const 2)).sub (v.const_mul D)).congr_deriv
  dsimp only [A,B,C,D];ring
 rw [circular,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>der t) (by apply Continuous.intervalIntegrable;fun_prop)]
 simp [F]
def phase1(φ:ℝ):ℂ:=(cos φ:ℂ)-Complex.I*(sin φ:ℂ)
theorem shifted_phase(a b c d e f:ℂ)(χ α:ℝ):
 circular (fun φ=>phase1 φ*linearHarm a b φ χ α*linearHarm c d φ χ α*linearHarm e f φ χ α)=
 circular (fun φ=>linearHarm a b φ χ α*linearHarm c d φ χ α*linearHarm e f φ χ α*linearHarm 1 0 φ χ α):=by
 let l:=fun φ=>linearHarm a b φ χ α*linearHarm c d φ χ α*linearHarm e f φ χ α
 let p:=fun φ=>l φ*linearHarm 1 0 φ χ α
 let q:=fun φ:ℝ=>(sin φ:ℂ)*l φ
 have he: (fun φ=>phase1 φ*linearHarm a b φ χ α*linearHarm c d φ χ α*linearHarm e f φ χ α)=fun φ=>p φ-Complex.I*q φ:=by
  funext φ;unfold p q l phase1 linearHarm;ring
 have H:circular q=0:=by unfold q l linearHarm;convert sine_weight a (Complex.I*b*(cos χ:ℂ)*(sin α:ℂ)) c (Complex.I*d*(cos χ:ℂ)*(sin α:ℂ)) e (Complex.I*f*(cos χ:ℂ)*(sin α:ℂ)) using 1;congr 1;funext φ;ring
 rw [he];change circular (fun φ=>p φ-Complex.I*q φ)=circular p
 have hp:IntervalIntegrable p volume 0 (2*π):=by apply Continuous.intervalIntegrable;unfold p l linearHarm;fun_prop
 have hq:IntervalIntegrable q volume 0 (2*π):=by apply Continuous.intervalIntegrable;unfold q l linearHarm;fun_prop
 unfold circular at H ⊢
 rw [intervalIntegral.integral_sub hp (hq.const_mul _),intervalIntegral.integral_const_mul]
 have h0:(∫φ in 0..(2*π),q φ)=0:=(div_eq_zero_iff.mp H).resolve_right (by positivity)
 rw [h0,mul_zero,sub_zero]
theorem orbit_three_phase(a b c d e f:ℂ):
 orbit (fun φ χ α=>phase1 φ*linearHarm a b φ χ α*linearHarm c d φ χ α*linearHarm e f φ χ α)=
 3*a*c*e/8-(a*d*f+b*c*f+b*d*e)/8:=by
 have E:=orbit_four a b c d e f 1 0
 unfold orbit at E ⊢
 simp_rw [shifted_phase]
 convert E using 1 <;>ring
end AdS5CFT4.Protected.GiantHHL
#print axioms AdS5CFT4.Protected.GiantHHL.orbit_three_phase
