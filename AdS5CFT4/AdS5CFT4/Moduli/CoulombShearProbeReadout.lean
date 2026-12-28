import AdS5CFT4.Moduli.CoulombShearDispersion
import AdS5CFT4.Moduli.CoulombThresholdWarpRead
/-! Selected probe-to-source contribution of the canonical massive
Txy scalar pair. The same actual mixed color projector and transverse
flavor trace as the neutral scalar source select the roots; each
nonzero matrix element independently carries the shear factor.
This selected Gaussian response is not the full stress tensor. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShear
open CoulombThreshold StaticForce MultiPhoton Real MeasureTheory Finset
open scoped BigOperators

def probeShearSpectrum{N:ℕ}(g:ℝ)(x:Positions (N+1))(B:RootPair (N+1)→FullScalarFrame)(s:ℝ):ℝ:=
 ∑a:Fin N,∑b:Fin N,∑i:Fin 5,∑j:Fin 5,
   Complex.normSq (probeAmp B a b i j)*stressThreshold (probeMass g x a) s

theorem actual_probe_shear_spectrum{N:ℕ}(g:ℝ)(x:Positions (N+1))
 (B:RootPair (N+1)→FullScalarFrame)(s:ℝ):
 probeShearSpectrum g x B s=5*∑a:Fin N,stressThreshold (probeMass g x a) s:=by
 unfold probeShearSpectrum
 rw [mul_sum]
 apply sum_congr rfl
 intro a _
 rw [sum_eq_single a]
 · simp only [actual_probe_amplitude,true_and,apply_ite Complex.normSq,Complex.normSq_one,Complex.normSq_zero,←sum_mul]
   have E:(∑i:Fin 5,∑j:Fin 5,if i=j then (1:ℝ) else 0)=5:=by simp
   rw [E]
 · intro b _ h;simp [actual_probe_amplitude,h.symm]
 · intro H;exact (H (mem_univ a)).elim

def probeShearInverse{N:ℕ}(g:ℝ)(x:Positions (N+1))(B:RootPair (N+1)→FullScalarFrame):ℝ:=
 ∫s:ℝ,probeShearSpectrum g x B s/s^5

theorem actual_probe_shear_inverse {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀a:Fin N,rootD x (probePairIndex a)≠0)(B:RootPair (N+1)→FullScalarFrame):
 Integrable (fun s:ℝ=>probeShearSpectrum g x B s/s^5) ∧
 probeShearInverse g x B=∑a:Fin N,1/(48384*π^2*(probeMass g x a)^4):=by
 have A(a:Fin N):Integrable (shearInverse (probeMass g x a)) ∧
    (∫s:ℝ,shearInverse (probeMass g x a) s)=shearFourth (probeMass g x a):=
   actual_shear_inverse_moment (actual_probe_mass_pos gp x sep a)
 have E:(fun s:ℝ=>probeShearSpectrum g x B s/s^5)=
   fun s:ℝ=>∑a:Fin N,5*shearInverse (probeMass g x a) s:=by
  funext s
  rw [actual_probe_shear_spectrum,mul_sum,sum_div]
  apply sum_congr rfl;intro a _
  unfold shearInverse
  ring
 refine ⟨?_,?_⟩
 · rw [E]
   exact integrable_finsetSum univ (fun a _=>(A a).1.const_mul _)
 · unfold probeShearInverse
   rw [E,integral_finsetSum univ (fun a _=>(A a).1.const_mul _)]
   apply sum_congr rfl;intro a _
   rw [integral_const_mul,(A a).2]
   unfold shearFourth
   ring

theorem actual_shear_scalar_ratio {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀a:Fin N,rootD x (probePairIndex a)≠0)(B:RootPair (N+1)→FullScalarFrame):
 probeInverseMoment g x B=252*probeShearInverse g x B:=by
 rw [(actual_probe_inverse_moment gp x sep B).2,(actual_probe_shear_inverse gp x sep B).2,mul_sum]
 apply sum_congr rfl;intro a _
 ring

theorem actual_warp_from_shear {N:ℕ}{α g gs:ℝ}(ap:0<α)(gp:0<g)
 (x:Positions (N+1))(sep:∀a:Fin N,rootD x (probePairIndex a)≠0)
 (B:RootPair (N+1)→FullScalarFrame)(hInf:ℝ):
 multiWarp hInf (fun j:Fin N=>centerD3 α g x j.succ) (fun _=>d3Charge gs α 1)
   (centerD3 α g x 0)-hInf=(12096*gs/(π*α^2))*probeShearInverse g x B:=by
 rw [(actual_probe_shear_inverse gp x sep B).2]
 unfold multiWarp
 rw [add_sub_cancel_left,mul_sum]
 apply sum_congr rfl;intro j _
 rw [probe_actual_string_distance ap]
 have m:probeMass g x j≠0:=(actual_probe_mass_pos gp x sep j).ne'
 unfold d3Charge stringScale
 simp only [Nat.cast_one,mul_one]
 field_simp [m,ap.ne',pi_ne_zero]
 <;>ring

#print axioms actual_probe_shear_inverse
#print axioms actual_shear_scalar_ratio
#print axioms actual_warp_from_shear
end AdS5CFT4.Moduli.CoulombShear
