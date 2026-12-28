import AdS5CFT4.SUSY.OneLoopCrossedPoleRow
import AdS5CFT4.SUSY.HahnDoublePole

/-! # Actual simultaneous principal part of the six-Gamma one-loop inverse
At s=4,t=4+2n the doubly simple Mellin datum has a Gamma-dressed
triple pole in each independent variable. The 1/16 in the observable
readout is not a convention inserted after the fact: two factors of
1/2 are from s=2p,t=2q, and two from the second exponential Taylor jets.
Only this singular row is being tested, not a global meromorphic sum. -/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.OneLoopLC
open TwistFour Hahn

abbrev hole:=𝓝[≠] (0:ℂ)
def cancelGamma (n:ℕ)(h:ℂ):=h^2*Complex.Gamma (-(n:ℂ)-h)^2
theorem gamma_limits (n:ℕ):Tendsto (cancelGamma n) hole (𝓝 (1/(n.factorial:ℂ)^2)):=by
  induction n with
  | zero=>
    have a:Tendsto (fun h:ℂ↦ -h) hole hole:=by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by have T:Tendsto (fun h:ℂ↦h) hole (𝓝 0):=nhdsWithin_le_nhds; simpa using T.neg,?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx;exact neg_ne_zero.mpr hx
    have G:=(Complex.tendsto_self_mul_Gamma_nhds_zero.comp a).pow 2
    norm_num; unfold cancelGamma
    apply (show Tendsto (fun h:ℂ↦(-h*Complex.Gamma (-h))^2) hole (𝓝 1) from by simpa [Function.comp_def] using G).congr' _
    filter_upwards with x;push_cast;ring
  | succ n ih=>
    let d:=fun h:ℂ↦ -(n:ℂ)-h-1
    have D:Tendsto d hole (𝓝 (-(n:ℂ)-1)):=by
      have t:Tendsto (fun x:ℂ↦x) hole (𝓝 0):=nhdsWithin_le_nhds
      simpa [d] using (t.const_sub (-(n:ℂ))).sub_const 1
    have ne: -(n:ℂ)-1≠0:=by intro h;have z:=congrArg Complex.re h;simp at z;linarith only [z,Nat.cast_nonneg (α:=ℝ) n]
    have H:=ih.div (D.pow 2) (pow_ne_zero 2 ne)
    have k:(1/(n.factorial:ℂ)^2)/(-(n:ℂ)-1)^2=1/((n+1).factorial:ℂ)^2:=by
      rw [Nat.factorial_succ];push_cast;field_simp [ne,(by exact_mod_cast Nat.succ_ne_zero n:(n:ℂ)+1≠0)] <;>ring
    rw [←k];apply H.congr'
    filter_upwards [D.eventually_ne ne] with x X
    have g:Complex.Gamma (-(n:ℂ)-x)=d x*Complex.Gamma (d x):=by rw [←Complex.Gamma_add_one _ X];congr 1;unfold d;ring
    change (x^2*Complex.Gamma (-(n:ℂ)-x)^2)/(d x)^2=x^2*Complex.Gamma (-((n+1:ℕ):ℂ)-x)^2;rw [g]
    have e: -((n+1:ℕ):ℂ)-x=d x:=by unfold d;push_cast;ring
    rw [e];field_simp [X]

def triple (C:ℂ)(n:ℕ)(v:ℂ × ℂ):=v.1^3*v.2^3*
    (Complex.Gamma (-v.1)*Complex.Gamma (-(n:ℂ)-v.2)*Complex.Gamma (4+n+v.1+v.2))^2*
    (C/((2*v.1)*(2*v.2)))

theorem triple_limit (C:ℂ)(n:ℕ): Tendsto (triple C n) (hole ×ˢ hole)
    (𝓝 (C*((n+1:ℂ)*(n+2)*(n+3))^2/4)):=by
  have idx:Tendsto (fun t:ℂ↦t) hole (𝓝 0):=nhdsWithin_le_nhds
  have A:Tendsto (fun v:ℂ × ℂ↦v.1) (hole ×ˢ hole) (𝓝 0):=idx.comp tendsto_fst
  have B:Tendsto (fun v:ℂ × ℂ↦v.2) (hole ×ˢ hole) (𝓝 0):=idx.comp tendsto_snd
  have P:Tendsto (fun v:ℂ × ℂ↦4+(n:ℂ)+v.1+v.2) (hole ×ˢ hole) (𝓝 (4+(n:ℂ))):=by
    simpa using (A.const_add (4+(n:ℂ))).add B
  have D:0<(4+(n:ℂ)).re:=by simp;positivity
  have H:=((gamma_limits 0).comp (tendsto_fst (f:=hole) (g:=hole))).mul ((gamma_limits n).comp tendsto_snd) |>.mul
      (((gamma_diff D).continuousAt.tendsto.comp P).pow 2)
  have G:Complex.Gamma (4+(n:ℂ))=((n+3).factorial:ℂ):=by
    rw [show 4+(n:ℂ)=((n+3:ℕ):ℂ)+1 by push_cast;ring,Complex.Gamma_nat_eq_factorial]
  have K: (C/4)*((1/((0:ℕ).factorial:ℂ)^2*(1/(n.factorial:ℂ)^2))*Complex.Gamma (4+(n:ℂ))^2)=C*((n+1:ℂ)*(n+2)*(n+3))^2/4:=by
    rw [G];norm_num;rw [show n+3=n+2+1 by omega,Nat.factorial_succ (n+2),show n+2=n+1+1 by omega,
      Nat.factorial_succ (n+1),Nat.factorial_succ n];push_cast;field_simp [(by exact_mod_cast Nat.factorial_ne_zero n:(n.factorial:ℂ)≠0)] <;>ring
  rw [←K];apply (H.const_mul (C/4)).congr'
  filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s:={0}ᶜ)),tendsto_snd.eventually (self_mem_nhdsWithin (s:={0}ᶜ))] with v x y
  change v.1≠0 at x;change v.2≠0 at y
  unfold triple cancelGamma;norm_num;field_simp [x,y] <;>ring

theorem character (r:ℝ):iteratedDeriv 2 (fun z:ℂ↦Complex.exp ((r:ℂ)*z)) 0/2=(r:ℂ)^2/2:=by
  let K:=fun z:ℂ↦Complex.exp ((r:ℂ)*z)
  have d (z:ℂ):HasDerivAt K (K z*r) z:=by unfold K;simpa using (((hasDerivAt_id z).const_mul (r:ℂ)).cexp)
  have E:deriv K=fun z↦K z*r:=funext (fun z↦(d z).deriv)
  change iteratedDeriv 2 K 0/2=_
  rw [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,E,((d 0).mul_const (r:ℂ)).deriv]
  simp [K,pow_two]

theorem row_readout (n:ℕ)(C:ℝ):((C:ℂ)*((n+1:ℂ)*(n+2)*(n+3))^2/4)*(1/2)*(1/2)=(readout n C:ℂ):=by
  unfold readout;push_cast;ring

#print axioms triple_limit
#print axioms character
end AdS5CFT4.SUSY.OneLoopLC
