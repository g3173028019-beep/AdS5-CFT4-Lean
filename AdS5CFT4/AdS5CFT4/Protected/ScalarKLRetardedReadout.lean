import AdS5CFT4.Protected.ScalarKLRetardedGammaBranch
import AdS5CFT4.Protected.ScalarKLRetardedScheme
import AdS5CFT4.Protected.ScalarKLRetardedSpacelike
import AdS5CFT4.Protected.ScalarKLRetardedBulkNorm

/-! Readout: independent noninteger Gamma coefficient and
integer logarithmic branch have exactly the measured Lorentzian
cut of the original subtracted spectral integral. Difference of
absorptive parts tends to zero, not a claim the finite real
contact schemes are identical. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open Real Complex Set Filter
open scoped Topology
theorem gamma_cut_agreement(n:ℕ)(d M s:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s)
    (hS:Real.sin (π*(d-1))≠0):
    Tendsto (fun e:ℝ=>(gammaNonlocal d (retPole s e)-retardedTransform n d M s e).im)
      (𝓝[>] 0) (𝓝 0):=by
  have H:=(gamma_branch_cut d s hs hS).sub (actual_retarded_cut n d M s hd hn hM hs)
  simpa [Complex.sub_im] using H
theorem integer_cut_agreement(n m:ℕ)(M s:ℝ)(hn:m<n)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>((rhoFactor ((m:ℝ)+2):ℂ)*integerNonlocal m (retPole s e)-
      retardedTransform n ((m:ℝ)+2) M s e).im) (𝓝[>] 0) (𝓝 0):=by
  have H1:1<(m:ℝ)+2:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have H2:(m:ℝ)+2<(n:ℝ)+2:=by exact_mod_cast (show m+2<n+2 by omega)
  have A:=(integer_log_actual_branch m s hs).const_mul (rhoFactor ((m:ℝ)+2))
  have B:=actual_retarded_cut n ((m:ℝ)+2) M s H1 H2 hM hs
  have C:=A.sub B
  have E:rhoFactor ((m:ℝ)+2)*(π*s^m)=π*density ((m:ℝ)+2) s:=by
    unfold density
    rw [show (m:ℝ)+2-2=(m:ℝ) by ring,Real.rpow_natCast]
    ring
  rw [E,sub_self] at C
  simpa [Complex.mul_im,Complex.sub_im] using C
#print axioms gamma_cut_agreement
#print axioms integer_cut_agreement
end AdS5CFT4.Protected.ScalarKL
