import AdS5CFT4.SUSY.RankNormalMode
/-! Selected ℓ=0 standard Dirichlet scalar of the magnetic
rank-jump D5. In unit open AdS4 radial z, true dimensionless
m²=−2. Euclidean momentum p>0; source φ/z→a. The actual
quadratic action is measured by RankNormalMode with the
constant S² harmonic, and W=−S_E is the classical input. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankNormalResponse
open Real Filter Set
open scoped Topology
open AdS5CFT4.SUSY.RankNormal (c)
def mode(p z:ℝ):ℝ:=z*exp (-p*z)
def flux(p z:ℝ):ℝ:=(1-p*z)*exp (-p*z)/z^2
lemma wave_jet(p z:ℝ):HasDerivAt (mode p) ((1-p*z)*exp (-p*z)) z:=by
 have E:=((hasDerivAt_id' z).const_mul (-p)).exp
 apply ((hasDerivAt_id' z).mul E).congr_deriv
 ring
lemma flux_jet(p:ℝ){z:ℝ}(H:0<z):
 HasDerivAt (flux p) (p^2*mode p z/z^2-2*mode p z/z^4) z:=by
 have A:= (hasDerivAt_const z (1:ℝ)).fun_sub ((hasDerivAt_id' z).const_mul p)
 have B:=((hasDerivAt_id' z).const_mul (-p)).exp
 have D:HasDerivAt (fun t:ℝ=>t^2) (2*z) z:=by
  simpa using hasDerivAt_pow 2 z
 unfold flux
 apply ((A.mul B).div D (pow_ne_zero 2 H.ne')).congr_deriv
 unfold mode
 field_simp [H.ne'] <;>ring
theorem original_KG(p:ℝ){z:ℝ}(H:0<z):
 deriv (fun t=>deriv (mode p) t/t^2) z=p^2*mode p z/z^2-2*mode p z/z^4:=by
 have F:(fun t=>deriv (mode p) t/t^2)=flux p:=funext fun t=>by rw [(wave_jet p t).deriv,flux]
 rw [F,(flux_jet p H).deriv]
theorem actual_primitive(p:ℝ){z:ℝ}(H:0<z):
 HasDerivAt (fun t=>mode p t*flux p t)
  ((deriv (mode p) z)^2/z^2+p^2*(mode p z)^2/z^2-2*(mode p z)^2/z^4) z:=by
 apply ((wave_jet p z).mul (flux_jet p H)).congr_deriv
 rw [(wave_jet p z).deriv,flux]
 field_simp [H.ne'] <;>ring
def bare(K a p z:ℝ):ℝ:= -K/2*a^2*mode p z*flux p z
def counter(K a p z:ℝ):ℝ:=K/2*a^2*(mode p z)^2/z^3
def total(K a p z:ℝ):ℝ:=bare K a p z+counter K a p z
lemma exact_cutoff(K a p:ℝ){z:ℝ}(H:0<z):
 total K a p z=K/2*a^2*p*exp (-2*p*z):=by
 unfold total bare counter mode flux
 rw [show -2*p*z= -p*z+(-p*z) by ring,Real.exp_add]
 field_simp [H.ne'] <;>ring
theorem renormalized(K a p:ℝ):Tendsto (total K a p) (𝓝[>] 0) (𝓝 (K/2*a^2*p)):=by
 have H:ContinuousAt (fun z:ℝ=>K/2*a^2*p*exp (-2*p*z)) 0:=by fun_prop
 have L:=H.continuousWithinAt.tendsto (s:=Ioi 0)
 simp at L
 apply L.congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 exact (exact_cutoff K a p hz).symm
lemma decay(p:ℝ)(P:0<p):Tendsto (fun z:ℝ=>exp (-2*p*z)) atTop (𝓝 0):=
 tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
theorem regular_IR(K a p:ℝ)(P:0<p):Tendsto (bare K a p) atTop (𝓝 0):=by
 have H:=(((tendsto_inv_atTop_zero (α:=ℝ)).sub_const p).mul (decay p P)).const_mul (-K/2*a^2)
 simp at H
 apply H.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
 unfold bare flux mode
 rw [show -2*p*z= -p*z+(-p*z) by ring,exp_add]
 field_simp [hz.ne'] <;>ring
def generator(K p a:ℝ):ℝ:= -K/2*a^2*p
theorem generator_first(K p a:ℝ):HasDerivAt (generator K p) (-K*a*p) a:=by
 unfold generator
 apply (((hasDerivAt_pow 2 a).const_mul (-K/2)).mul_const p).congr_deriv
 simp
 ring
theorem actual_kernel(K p a:ℝ):HasDerivAt (deriv (generator K p)) (-K*p) a:=by
 rw [show deriv (generator K p)=fun t=> -K*t*p from funext fun t=>(generator_first K p t).deriv]
 simpa using (((hasDerivAt_id' a).const_mul (-K)).mul_const p)
def physicalCoeff(T5 L q:ℝ):ℝ:=4*π*T5*L^6*(c q)^2/sqrt (c q)
theorem physical_flux_coeff(N:ℕ)(T5 L q λ:ℝ)
 (dict:T5*L^6=(N:ℝ)*sqrt λ/(8*π^4)):
 physicalCoeff T5 L q=(N:ℝ)*sqrt λ/(2*π^3)*(c q)^2/sqrt (c q):=by
 unfold physicalCoeff
 rw [show 4*π*T5*L^6=4*π*(T5*L^6) by ring,dict]
 field_simp [Real.pi_ne_zero] <;>ring
#print axioms original_KG
#print axioms actual_primitive
#print axioms renormalized
#print axioms regular_IR
#print axioms actual_kernel
#print axioms physical_flux_coeff
end AdS5CFT4.SUSY.RankNormalResponse
