import AdS5CFT4.Moduli.CoulombShearHessianMath
/-! Derivatives of the literal finite-colour selected shear inverse
spectral moment when the probe Cartan position moves, all source
colours held fixed. This is local, away from collision. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShear
open CoulombThreshold StaticForce MultiPhoton Real MeasureTheory Finset Set Filter
open scoped BigOperators Topology

def probeShift {N:ℕ}(x:Positions (N+1))(v:RealSix)(t:ℝ):Positions (N+1):=
 fun i I=>x i I+if i=0 then t*v I else 0

def probeD {N:ℕ}(x:Positions (N+1))(j:Fin N):RealSix:=rootD x (probePairIndex j)

theorem actual_root_shift {N:ℕ}(x:Positions (N+1))(v:RealSix)(t:ℝ)(j:Fin N):
 rootD (probeShift x v t) (probePairIndex j)=movedD (probeD x j) v t:=by
 funext I
 simp [rootD,probePairIndex,displacement,probeShift,probeD,movedD,Fin.succ_ne_zero]
 ring

theorem shifted_mass_fourth {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))(v:RealSix)(t:ℝ)(j:Fin N):
 (probeMass g (probeShift x v t) j)^4=g^4*(shiftedSq (probeD x j) v t)^2:=by
 unfold probeMass CoulombThreshold.rootMass
 rw [physical_mass_exact gp,←rootD,actual_root_shift,mul_pow]
 have P:0≤shiftedSq (probeD x j) v t:=by unfold shiftedSq massSq;exact sum_nonneg fun _ _=>sq_nonneg _
 have Q:(sqrt (shiftedSq (probeD x j) v t))^4=(shiftedSq (probeD x j) v t)^2:=by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt P]
 change g^4*(sqrt (shiftedSq (probeD x j) v t))^4=g^4*(shiftedSq (probeD x j) v t)^2
 rw [Q]

theorem shifted_sep {N:ℕ}(x:Positions (N+1))(v:RealSix)(t:ℝ)
 (P:∀j:Fin N,0<shiftedSq (probeD x j) v t):
 ∀j:Fin N,rootD (probeShift x v t) (probePairIndex j)≠0:=by
 intro j
 rw [actual_root_shift]
 intro H
 have J:=P j
 unfold shiftedSq at J
 rw [H] at J
 simp [massSq] at J

def sumInv {N:ℕ}(g:ℝ)(x:Positions (N+1))(v:RealSix)(t:ℝ):ℝ:=
 (1/(48384*π^2))*∑j:Fin N,invW g (probeD x j) v t
def sumInvD {N:ℕ}(g:ℝ)(x:Positions (N+1))(v:RealSix)(t:ℝ):ℝ:=
 (1/(48384*π^2))*∑j:Fin N,invWD g (probeD x j) v t
def sumInvDD {N:ℕ}(g:ℝ)(x:Positions (N+1))(v:RealSix)(t:ℝ):ℝ:=
 (1/(48384*π^2))*∑j:Fin N,invWDD g (probeD x j) v t

theorem actual_shifted_shear_moment {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))(v:RealSix)(t:ℝ)
 (P:∀j:Fin N,0<shiftedSq (probeD x j) v t)(B:RootPair (N+1)→FullScalarFrame):
 probeShearInverse g (probeShift x v t) B=sumInv g x v t:=by
 rw [(actual_probe_shear_inverse gp _ (shifted_sep x v t P) B).2]
 unfold sumInv
 rw [mul_sum]
 apply sum_congr rfl
 intro j _
 rw [shifted_mass_fourth gp x v t j]
 unfold invW
 ring

theorem shifted_positive_near {N:ℕ}(x:Positions (N+1))(v:RealSix)(t:ℝ)
 (P:∀j:Fin N,0<shiftedSq (probeD x j) v t):
 ∀ᶠ s in 𝓝 t,∀j:Fin N,0<shiftedSq (probeD x j) v s:=by
 apply Filter.eventually_all.mpr
 intro j
 exact (shifted_sq_jet (probeD x j) v t).continuousAt (Ioi_mem_nhds (P j))

-- No regularity of frame choices is needed because the independently
-- measured inclusive color/flavor sum is frame-independent.
theorem actual_shifted_shear_jet {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))(v:RealSix)(t:ℝ)
 (P:∀j:Fin N,0<shiftedSq (probeD x j) v t)
 (B:ℝ→RootPair (N+1)→FullScalarFrame):
 HasDerivAt (fun s=>probeShearInverse g (probeShift x v s) (B s)) (sumInvD g x v t) t:=by
 have H:HasDerivAt (sumInv g x v) (sumInvD g x v t) t:=
  (HasDerivAt.fun_sum (fun j (_:j∈Finset.univ)=>invW_jet gp (probeD x j) v (P j))).const_mul _
 apply H.congr_of_eventuallyEq
 filter_upwards [shifted_positive_near x v t P] with s hs
 exact actual_shifted_shear_moment gp x v s hs (B s)

theorem actual_shifted_shear_second {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))(v:RealSix)
 (sep:∀j:Fin N,probeD x j≠0)(B:ℝ→RootPair (N+1)→FullScalarFrame):
 HasDerivAt (deriv (fun s=>probeShearInverse g (probeShift x v s) (B s))) (sumInvDD g x v 0) 0:=by
 have P(j:Fin N):0<shiftedSq (probeD x j) v 0:=by rw [shiftedSq_zero];exact mass_pos (sep j)
 have H:HasDerivAt (sumInvD g x v) (sumInvDD g x v 0) 0:=
  (HasDerivAt.fun_sum (fun j (_:j∈Finset.univ)=>invWD_jet gp (probeD x j) v (P j))).const_mul _
 apply H.congr_of_eventuallyEq
 filter_upwards [shifted_positive_near x v 0 P] with s hs
 exact (actual_shifted_shear_jet gp x v s hs B).deriv

theorem actual_spectral_harmonic {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀j:Fin N,probeD x j≠0)(B:Fin 6→ℝ→RootPair (N+1)→FullScalarFrame):
 (∑i:Fin 6,deriv (deriv (fun s=>probeShearInverse g (probeShift x (scalarAxis i) s) (B i s))) 0)=0:=by
 simp_rw [(actual_shifted_shear_second gp x _ sep (B _)).deriv]
 unfold sumInvDD
 rw [←mul_sum,sum_comm]
 simp [six_axis_harmonic]

#print axioms actual_shifted_shear_moment
#print axioms actual_shifted_shear_jet
#print axioms actual_shifted_shear_second
#print axioms actual_spectral_harmonic
end AdS5CFT4.Moduli.CoulombShear
