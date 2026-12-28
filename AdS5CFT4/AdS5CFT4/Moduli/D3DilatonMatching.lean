import AdS5CFT4.Moduli.D3KelvinScattering

/-! Transmission is read at the exact self-dual radius x=a. No
outer/inner overlap radius, arbitrary matching phases or fitted
absorption constants are inserted. The final limit isolates exactly
which normalized exterior Jost datum is still needed. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb
open Complex Real Filter Set
open scoped Topology
def connection (a:ℝ)(f fp:ℂ):ℂ:=
  W a (amp a a*f) (kSlope a a f fp) f fp/(2*I)
def absorption (a:ℝ)(f fp:ℂ):ℝ:=1/‖connection a f fp‖^2

theorem extract_incoming {x:ℝ}{u du v dv b db A B:ℂ}
    (flux:W x b db v dv=2*I)(values:u=A*b+B*v)(slopes:du=A*db+B*dv):
    A=W x u du v dv/(2*I) :=by
  rw [values,slopes];unfold W at *
  field_simp;linear_combination (norm:=ring_nf) -A*flux

theorem self_measure {a:ℝ}(ha:0<a)(f fp:ℂ) :
    let G:=(a:ℂ)^4*f
    let aGp:=4*(a:ℂ)^4*f+(a:ℂ)^5*fp
    (a:ℂ)^4*connection a f fp=(2*G*aGp-4*G^2)/(2*I) :=by
  have nz:(a:ℂ)≠0:=by exact_mod_cast ha.ne'
  simp only [connection,W,amp,kSlope,invRad,Complex.ofReal_div,Complex.ofReal_pow];field_simp <;>ring

theorem connection_limit {f fp:ℝ→ℂ}{C:ℂ}
    (g:Tendsto (fun a:ℝ↦(a:ℂ)^4*f a) (𝓝[>] 0) (𝓝 C))
    (s:Tendsto (fun a:ℝ↦4*(a:ℂ)^4*f a+(a:ℂ)^5*fp a) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun a:ℝ↦(a:ℂ)^4*connection a (f a) (fp a)) (𝓝[>] 0) (𝓝 (2*I*C^2)) :=by
  have q:Tendsto (fun a:ℝ↦(2*((a:ℂ)^4*f a)*(4*(a:ℂ)^4*f a+(a:ℂ)^5*fp a)-4*((a:ℂ)^4*f a)^2)/(2*I))
      (𝓝[>] 0) (𝓝 ((2*C*0-4*C^2)/(2*I))):=
    ((((g.const_mul 2).mul s).sub ((g.pow 2).const_mul 4)).div_const (2*I))
  have w:(2*C*0-4*C^2)/(2*I)=2*I*C^2 :=by
    field_simp;linear_combination (norm:=ring_nf) -4*C^2*Complex.I_sq
  rw [w] at q
  apply q.congr';filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with a ha using (self_measure ha _ _).symm

theorem probability_limit {f fp:ℝ→ℂ}{C:ℂ}(nz:C≠0)
    (g:Tendsto (fun a:ℝ↦(a:ℂ)^4*f a) (𝓝[>] 0) (𝓝 C))
    (s:Tendsto (fun a:ℝ↦4*(a:ℂ)^4*f a+(a:ℂ)^5*fp a) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun a↦absorption a (f a) (fp a)/a^8) (𝓝[>] 0) (𝓝 (1/(4*‖C‖^4))) :=by
  have h:=((connection_limit g s).norm.pow 2).inv₀ (by simp [nz])
  have val:‖(2:ℂ)*I*C^2‖^2=4*‖C‖^4:=by simp [norm_mul,norm_pow];ring
  rw [val] at h; rw [one_div]
  apply h.congr';filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with a ha
  have p:0<a:=ha
  simp [absorption,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos p,div_eq_mul_inv];ring

#print axioms probability_limit
end AdS5CFT4.Moduli.Absorb
