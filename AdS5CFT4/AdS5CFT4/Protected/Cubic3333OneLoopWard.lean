import AdS5CFT4.Protected.Cubic3333OneLoopColor
import AdS5CFT4.Protected.StressTensorWardFactor
import AdS5CFT4.Protected.KonishiMixedOPELog
/-! Actual weight-three one-loop color factors and their Ward
polynomial. The N=2 insertion reduction to the scalar box and
lifting its pure harmonic projection to the full R polynomial
are the physical inputs of hep-th/0301058 Eqs.3.33,5.2,5.6;
the actual finite-color two-channel equality, canonical norm,
and Ward factor are proved, not a planar degeneracy assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Real AdS5CFT4.Protected.KonishiVertex

variable {K:Type*} [Field K]
def wardProp(U V A B C:K):K:=
 U*A^2+B^2+V*C^2+(V-U-1)*A*B+(1-U-V)*A*C+(U-V-1)*B*C

def pureInsertion(U V A B c1 c2:K):K:=
 U*c1*A^3+(U*c2+(V-U-1)*c1)*A^2*B+((V-U-1)*c2+c1)*A*B^2+c2*B^3

theorem pure_insertion_factor(U V A B c1 c2:K)(h:c1=c2):
 pureInsertion U V A B c1 c2=c1*wardProp U V A B 0*(A+B):=by
 subst c2
 unfold pureInsertion wardProp
 ring

theorem actual_cubic_pure_insertion{N:ℕ}(hN:N≠0)(U V A B:ℂ):
 pureInsertion U V A B (cM1 N) (cM2 N)=cM1 N*wardProp U V A B 0*(A+B):=
 pure_insertion_factor U V A B _ _ (loop_channels_equal hN)

def liftedInsertion(U V A B C c:K):K:=c*wardProp U V A B C*(A+B+C)

/-- The exact R polynomial in the direct physical OPE convention
A=1, B=Uσ, C=Uτ/V agrees with the independently derived
superconformal four-twist prefactor, including the U/V factor. -/
theorem actual_ward_binding(U V S T:K)(hV:V≠0):
 wardProp U V 1 (U*S) (U/V*T)=U/V*Ward2222.invariantPref U V S T:=by
 unfold wardProp Ward2222.invariantPref
 field_simp
 ring

theorem actual_lift_binding(U V S T c:K)(hV:V≠0):
 liftedInsertion U V 1 (U*S) (U/V*T) c=
 c*(U/V*Ward2222.invariantPref U V S T)*(1+U*S+U/V*T):=by
 rw [liftedInsertion,actual_ward_binding U V S T hV]

/-- Dividing by the genuinely measured two external norms and
restoring the conventional scalar insertion factor gYM²/(16π²).
The latter is the diagrammatic source normalization input. -/
def realLoopScale(N:ℕ):ℝ:=(cM1 N/(norm3 N)^2).re/(16*π^2)

theorem actual_loop_scale{N:ℕ}(hN:3≤N):
 realLoopScale N= -(9:ℝ)*N/(8*π^2*((N:ℝ)^2-1)):=by
 rw [realLoopScale,normalized_loop_color hN]
 have E:-(18:ℂ)*N/((N:ℂ)^2-1)=((-(18:ℝ)*N/((N:ℝ)^2-1):ℝ):ℂ):=by push_cast;ring
 rw [E,Complex.ofReal_re]
 have H:(3:ℝ)≤N:=by exact_mod_cast hN
 field_simp [show (N:ℝ)^2-1≠0 by nlinarith,Real.pi_ne_zero]
 ring

theorem independent_konishi_coefficient{N:ℕ}(hN:3≤N):
 -realLoopScale N=(finiteKonishiCurve N 3)^2*gammaSlope N/2:=by
 rw [actual_loop_scale hN,actual_log_coefficient (show 2≤N by omega)]
 push_cast
 ring

#print axioms actual_cubic_pure_insertion
#print axioms actual_lift_binding
#print axioms independent_konishi_coefficient
end AdS5CFT4.Protected.CubicColor
