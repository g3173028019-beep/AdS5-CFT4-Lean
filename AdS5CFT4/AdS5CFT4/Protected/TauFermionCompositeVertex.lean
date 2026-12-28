import AdS5CFT4.Protected.TauFermionCompositeRephase
import AdS5CFT4.Moduli.D3Newton
/-! The first genuine scalar-pair × fermion-pair contact from
the original local charged derivative. The physical Lorentzian
kinetic convention is i ψbar γ^a(∇_a−iqQ_a)ψ, so its real
source multiplier is +qQ_a. The overall fermion kinetic norm
is removed independently, not fitted to a desired CFT coupling. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau.Composite
open Real Complex Filter AdS5CFT4.Moduli
open scoped Topology

def scalarScale(G5:ℝ):ℝ:=Real.sqrt (16*π*G5)
lemma scalarScale_sq{G5:ℝ}(hG:0<G5):scalarScale G5^2=16*π*G5:=by
 unfold scalarScale
 rw [Real.sq_sqrt (by positivity)]

theorem canonical_scalar_kinetic{G5:ℝ}(hG:0<G5)(p q:ℝ):
 -((scalarScale G5*p)^2+(scalarScale G5*q)^2)/(32*π*G5)= -(p^2+q^2)/2:=by
 rw [mul_pow,mul_pow,scalarScale_sq hG]
 field_simp [Real.pi_ne_zero,hG.ne'] <;>ring

def canonicalQ(G5 x y u v:ℝ):ℝ:=
 Qreal (scalarScale G5*x/2) (scalarScale G5*y/2)
  (scalarScale G5*u/2) (scalarScale G5*v/2)

theorem actual_canonical_Q{G5:ℝ}(hG:0<G5)(x y u v:ℝ):
 canonicalQ G5 x y u v=
 -4*π*G5*(x*v-y*u)/(1-4*π*G5*(x^2+y^2)):=by
 unfold canonicalQ Qreal gap
 rw [show scalarScale G5*y/2*(scalarScale G5*u/2)-scalarScale G5*x/2*(scalarScale G5*v/2)=
   scalarScale G5^2/4*(y*u-x*v) by ring,
   show 1-(scalarScale G5*x/2)^2-(scalarScale G5*y/2)^2=
   1-scalarScale G5^2/4*(x^2+y^2) by ring,scalarScale_sq hG]
 congr 1 <;>ring

def sourceVertex(G5 charge x y u v:ℝ):ℝ:=charge*canonicalQ G5 x y u v

theorem actual_local_vertex{G5:ℝ}(hG:0<G5)(q x y u v:ℝ):
 Tendsto (fun ε:ℝ=>sourceVertex G5 q (ε*x) (ε*y) (ε*u) (ε*v)/ε^2)
 (𝓝[≠] 0) (𝓝 (-4*π*G5*q*(x*v-y*u))):=by
 let F:ℝ→ℝ:=fun ε=> -4*π*G5*q*(x*v-y*u)/(1-4*π*G5*ε^2*(x^2+y^2))
 have C:ContinuousAt F 0:=by unfold F;fun_prop (disch:=norm_num)
 have V:F 0= -4*π*G5*q*(x*v-y*u):=by simp [F]
 have H:=C.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[≠] (0:ℝ)≤𝓝 0)
 rw [V] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with ε he
 have E:ε≠0:=he
 rw [sourceVertex,actual_canonical_Q hG]
 unfold F
 rw [show 1-4*π*G5*((ε*x)^2+(ε*y)^2)=1-4*π*G5*ε^2*(x^2+y^2) by ring]
 simp only [div_eq_mul_inv,mul_inv_rev]
 field_simp [E] <;>ring

theorem actual_dilatino_flux_coefficient{gs α L G10 G5 r:ℝ}
 (hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hr:0<r)
 {N:ℕ}(hN:0<N)
 (quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)(eh:EHZeroModeMatches L G10 G5):
 -4*π*G5*(3/2) = -3*π^2*L^3/(N:ℝ)^2:=by
 have F:=D3_five_newton_factor hg ha hL h10 h5 hr N quantized iib eh
 have J:=show (N:ℝ)≠0 by exact_mod_cast hN.ne'
 field_simp [h5.ne'] at F
 field_simp [J]
 linear_combination (1/2:ℝ)*F

#print axioms canonical_scalar_kinetic
#print axioms actual_local_vertex
#print axioms actual_dilatino_flux_coefficient
end AdS5CFT4.Protected.Tau.Composite
